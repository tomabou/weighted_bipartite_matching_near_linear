#!/usr/bin/env python3
"""Extend the bundled upstream source index with the two near-linear programs.

Run after "lake build BinaryNear Near". The input TSV is produced by
"lake env lean --run Tools/Index.lean". Only the browser index uses this file.
Proof replay works directly on the compiled declarations.
"""
from pathlib import Path
from collections import defaultdict
import argparse
import base64
import gzip
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TOP = "WM.weighted_bipartite_matching_strong"
BASIC = "WM.weighted_bipartite_matching_binary_isolation"
ALT = "WM.weighted_bipartite_matching_near_linear"

SHORTCUTS = [
    ["主定理", TOP], ["プログラム", "WM.BinaryNear.binaryProgram"],
    ["計算モデル", "WM.Machine.Cmd.run"], ["縮約", "WM.BinaryNear.P.certified"],
    ["絞り込み", "WM.BinaryNear.single_round"], ["操作数", "WM.BinaryNear.uniform"],
    ["ビット長", "WM.BinaryNear.trace_bits"], ["二回法", ALT],
]
HINTS = {
    TOP[3:]: ["任意の ε > 0 について一つの決定的プログラムで両目的を Oε(1 + m^(1+ε)) 操作で解きます。有理入力の長さを B とすると一値は B の10次、全記録は11次の上界を持ちます。",
              "具体的な定理","BinaryNear.sharper_for_plan","プログラム","BinaryNear.binaryProgram","入力","Instance","k ≥ 1 の版",BASIC[3:]],
    "BinaryNear.sharper_for_plan": ["k ≥ 3 を固定したとき、4kε ≥ 1 の全域で同じプログラムと定数が使えます。二つの答えを有理数上の記録に戻せます。",
              "正当性と時間","BinaryNear.program_spec","有理数の解","BinaryNear.rational_answers","各値と合計","BinaryNear.trace_bits","次数の計算","BinaryNear.lift_power"],
    "BinaryNear.trace_bits": ["第8節。実際の操作数 T と入力長 B から X = max(B + 1, T) を作ります。一値は O(X^9)、累計は O(X^10) ビットです。",
              "安全性","BinaryNear.certified","算術記録","Machine.Cmd.trace","作業配列","BinaryNear.traces","長さの定義","BinaryNear.bitLength"],
    "BinaryNear.rational_answers": ["有理数の入力を実数に埋め込んで計算した結果は、元の入力に対する最適解を同様に埋め込んだものです。",
              "解の埋め込み","BinaryNear.liftAnswers","入力の埋め込み","Bits.embed","二つの答え","CorrectAnswers"],
    BASIC[3:]: ["任意の ε > 0 に対し一つのプログラムで二つの最適化問題を解きます。時間は Oε(1 + m^(1+ε))。有理入力では算術記録の全ての値に既約分数のビット長上界が付きます。",
              "具体的な定理", "BinaryNear.for_plan", "プログラム", "BinaryNear.binaryProgram", "入力", "Instance"],
    "BinaryNear.for_plan": ["固定した k で 4kε ≥ 1 を満たす全ての ε に同じプログラムと定数を使えます。",
                            "正当性と時間", "BinaryNear.program_spec", "作業配列", "BinaryNear.traces",
                            "中間値", "BinaryNear.intermediate", "約分", "Near.reduced_bits"],
    "BinaryNear.binaryProgram": ["第2–3節。2回の本数自由最大化を組み合わせる状態付きプログラムです。",
                                 "外側の制御", "Near.P.both", "分岐", "BinaryNear.P.choose", "意味論", "Machine.Cmd.run"],
    "BinaryNear.P.choose": ["第3節。実行可能な単純グラフに対してサイズを測り、テストを1回行います。",
                            "サイズ検査", "Near.P.test", "小規模", "BinaryNear.P.quick",
                            "大規模", "BinaryNear.P.atLevel", "結果", "BinaryNear.P.optimal"],
    "BinaryNear.P.certified": ["第1・4節と付録A。全ての最適解を残し、残存辺の費用を共通の価格差にする縮約の証明です。",
                               "仕様", "BinaryNear.Certified", "仮の対角辺", "Near.seed_initial",
                               "停止時の等式", "BinaryNear.exit"],
    "BinaryNear.single_round": ["第5節。未処理辺数は一巡で元の 3/4 以下になります。",
                                "個別のテスト", "BinaryNear.trials_spec", "併合", "BinaryNear.merge_spec",
                                "全巡", "BinaryNear.thin_spec"],
    "BinaryNear.merge_spec": ["森の成分をいったん作り直し、成分間の辺だけで新しい併合を行います。",
                              "分離", "BinaryNear.single", "疎性", "BinaryNear.EndsOf.Separates.sparse",
                              "森", "BinaryNear.Free.add"],
    "BinaryNear.binary_costs": ["テストごとに費用は 0 か 1 です。元費用の桁を調べる操作はありません。",
                                "費用の式", "BinaryNear.prices", "実行構文", "BinaryNear.P.prices"],
    "BinaryNear.Free.unique": ["第5.4節。任意の辺ラベルが価格差になるとき、一本ずつ指示関数を使えば完全解は一意です。",
                               "復元", "BinaryNear.recover_spec", "次数一の行", "Near.Peel.spec"],
    "BinaryNear.uniform": ["第7節。大規模分岐での指数を評価し、サイズ検査の例外は有限和に吸収します。",
                           "総費用", "BinaryNear.price_bound", "指数の余裕", "Near.Plan.slack",
                           "検査の通過", "Near.passes_eventually", "実数の指数", "Near.Cost.real"],
    "Near.cost_bound": ["付録C。報告、森への配線、初期化と完了処理を足した動的縮約の次数です。",
                        "再帰の段", "Growth.fees", "テスト", "Near.safe"],
    "BinaryNear.intermediate": ["第8節。実際の時間とランクの証明を同じプログラムに使い、中間値の表現長を制限します。",
                                "安全性", "BinaryNear.certified", "入力長", "Bits.inputBits",
                                "多項式", "Near.exponent", "算術記録", "Machine.Cmd.trace"],
    "BinaryNear.certified": ["付録D。親子の入出力条件を保つ帰納法で、任意の段数の算術を検査します。",
                             "外側の検査", "Bits.Interfaces.binaryWhole", "段", "Bits.Interfaces.stage",
                             "森", "Bits.Interfaces.forest"],
    ALT[3:]: ["付録E。素数の逆数を使い縮約を二度行う別のプログラムについて、同じ形式の保証を与えます。",
              "具体的な定理", "Near.for_plan", "二回の縮約", "Near.two_spec",
              "一意性", "Near.Primes.subset_of_sum", "二値費用版", TOP[3:]],
    "Near.for_plan": ["素数の逆数を使う二回法です。主定理と同じ実行意味論、同じ形式のビット長上界を用います。",
                      "プログラム", "Near.program", "時間", "Near.program_spec", "ランク", "Near.certified"],
}

def declaration_graph(tsv):
    source = (ROOT / 'ProofIndex.html').read_text(encoding='utf-8')
    marker = '<script id="data" type="application/octet-stream">'
    prefix, body = source.split(marker)
    encoded, rest = body.split('</script>', 1)
    modules, decls = json.loads(gzip.decompress(base64.b64decode(encoded)))
    for mod, text in modules:
        if (ROOT / (mod.replace('.', '/')+'.lean')).read_text(encoding='utf-8') != text:
            raise ValueError(f'upstream source has changed in {mod}')
    for group in ('Near','BinaryNear'):
        for path in [ROOT / (group+'.lean'), *sorted((ROOT / group).rglob('*.lean'))]:
            modules.append(['.'.join(path.relative_to(ROOT).with_suffix('').parts),path.read_text(encoding='utf-8')])
    ids = {m: i for i, (m, _) in enumerate(modules)}
    rows, deps, seen = [], {}, set()
    for line in tsv.read_text(encoding='utf-8').splitlines():
        m, n, a, b, kind, *ds = line.split('\t')
        if m.partition('.')[0] not in ('Near','BinaryNear'):
            continue
        if m not in ids:
            raise ValueError(m)
        deps[n] = ds
        # Existing source index uses public names. Private names include
        # the defining module in order to keep them unambiguous.
        if int(a) and kind not in ('c','r'):
            rows.append([n,ids[m],int(a),int(b),kind,[]])
            seen.add(n)
    gen = {}
    for mod, idx in ids.items():
        if mod.partition('.')[0] in ('Near','BinaryNear'):
            for no, line in enumerate(modules[idx][1].splitlines(), 1):
                match = re.search(r'NearProof.generate\s+``\w+\s+`(\S+)\s+\d+',line)
                if match:
                    n = match.group(1)
                    if n not in deps:
                        raise ValueError('missing generated proof '+n)
                    if n not in seen:
                        rows.append([n,idx,no,no,"g",[]])
                    gen[n] = n
    if len(gen) != 6:
        raise ValueError(f'expected 6 generated proofs, got {len(gen)}')
    start = len(decls)
    decls.extend(sorted(rows,key=lambda row:(row[1],row[2],row[3],row[0])))
    dmap = {row[0]: i for i,row in enumerate(decls)}
    if len(dmap)!=len(decls):
        raise ValueError('duplicate declaration')
    def rep(n):
        k = re.sub(r'_sub\d+$','',n)
        if k in gen:
            return dmap[k]
        while n:
            if n in dmap:
                return dmap[n]
            n = n.rpartition('.')[0]
        return None
    edges = defaultdict(set)
    for n, children in deps.items():
        i = rep(n)
        if i is None or i<start:
            continue
        for child in children:
            j=rep(child)
            if j is not None and j != i:
                edges[i].add(j)
    for i in range(start,len(decls)):
        decls[i][5] = sorted(edges[i])
    for n,m,a,b,k,ds in decls:
        assert 1 <= a <= b <= len(modules[m][1].splitlines()), n
        assert all(0 <= i < len(decls) for i in ds), n
    for n in [*(k for _,k in SHORTCUTS), *('WM.'+k for k in HINTS),
              *('WM.'+k for v in HINTS.values() for k in v[2::2])]:
        if n not in dmap:
            raise ValueError('guide target missing '+n)
    payload = json.dumps([modules, decls],ensure_ascii=False,separators=(',',':')).encode()
    packed = base64.b64encode(gzip.compress(payload, compresslevel=9,mtime=0)).decode()
    print(len(modules),'files,',len(decls),'source entries,',len(rows),'additional entries')
    return prefix+marker+packed+'</script>'+rest

def generate(tsv):
    s=declaration_graph(tsv)
    s=s.replace('重み付き二部マッチング · Lean 証明索引','ほぼ線形時間の重み付き二部マッチング · Lean 証明索引')
    s=s.replace('<h1>重み付き二部マッチング ', '<h1>ほぼ線形時間の重み付き二部マッチング ')
    s=s.replace('BitBound/Main.lean','BinaryNear/Main.lean')
    s=s.replace('プロジェクトの Audit.lean と Tools/Replay.lean','プロジェクトの verify-binary.sh と verify-near.sh')
    s=s.replace('参照先は Lean の宣言の型と本体から抽出しました。','追加部分の参照先は Lean の宣言の型と本体から抽出しました。元の部分には同梱の ProofIndex.html を用いています。')
    i,j=s.index('const primary ='),s.index('const guide = {')
    s=s[:i]+f"const primary = '{TOP}';\nconst other = '{ALT}';\nconst basic = '{BASIC}';\nconst shortcuts = "+json.dumps(SHORTCUTS,ensure_ascii=False)+';\n'+s[j:]
    s=s.replace('const guide = {','const guide = '+json.dumps(HINTS,ensure_ascii=False,indent=1)[:-1]+',\n')
    i,j=s.index(' const parent=new Int32Array'),s.index(' function renderTrail')
    current=s[i:j].replace(' const parent=new',' const paths=root=>{\n const parent=new')
    s=s[:i]+current+''' return parent;
 };
 const fromPrimary=paths(root),fromBasic=paths(ids.get(basic)),fromOther=paths(ids.get(other));
'''+s[j:]
    s=s.replace('function renderTrail(i){', '''function renderTrail(i){
   const parent=fromPrimary[i]!==-2?fromPrimary:(fromBasic[i]!==-2?fromBasic:fromOther);
   const context=parent===fromPrimary?'主定理':parent===fromBasic?'k ≥ 1 の定理':'二回法の定理';''')
    s=s.replace("el('via').textContent='主定理から","el('via').textContent=context+'から")
    s=s.replace("j===root?'主定理':displayed(n)","parent[j]===-1?context:displayed(n)")
    s=s.replace('主定理からの参照経路','統合定理からの参照経路')
    return s

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('tsv',type=Path)
    parser.add_argument('--out',type=Path,default=ROOT/'NearProofIndex.html')
    args=parser.parse_args()
    product=generate(args.tsv)
    args.out.write_text(product, encoding='utf-8')
