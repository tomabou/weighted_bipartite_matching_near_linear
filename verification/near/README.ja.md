# ほぼ線形時間の重み付き二部マッチングの検証

[英語論文](../../paper/main.pdf) · [LaTeX](../../paper/main.tex) · [統合定理](../../BinaryNear/Main.lean#L312) · [プログラム](../../BinaryNear/Time.lean#L55) · [検査記録](binary-audit.txt) · [English](README.md)

英語論文の主定理は **`bash verify-binary.sh`** で検証できる。日本語の [短い証明](../../docs/short-proof.ja.pdf) と [詳細版](../../docs/near-linear.ja.pdf) も同じ二値費用の構成を扱う。`verify-near.sh` は日本語詳細版の付録 E で紹介する別の構成を検証する。従来の $O(1+m\sqrt n)$ 上界の検証記録は [一つ上のディレクトリ](../README.ja.md) にある。

## はじめに確認する箇所

[`WM.weighted_bipartite_matching_strong`](../../BinaryNear/Main.lean#L312) が統合定理である。任意の固定した実数 $\varepsilon>0$ に対して整数パラメータと正の整数定数 $C$ を選び、その後で入力を全称量化する。プログラムは [`binaryProgram`](../../BinaryNear/Time.lean#L55) で、サイズや桁数ごとに選び直さない。作業配列をどの状態から始めても、観測される答えと基本操作数の組は一意で、算術記録は順序まで同じになる。最適解そのものの一意性は仮定しない。最終作業配列の一致も要件には含まれない。

[`Interface.edge_list`](../../Tests/Interface.lean#L70) はこの定理の適用例である。入力は左右の頂点数と組 $(i,u,v,c)$ のリストで、辺番号 $i$ の重複禁止と両端の範囲だけを仮定する。記録の採用条件、総費用、完全性、入力長、算術記録のビット長を短い定義で記述し、`Cmd.run` の値と時間に結び付けた。同じファイルの [`Interface.rational_run`](../../Tests/Interface.lean#L162) は同一プログラムの有理入力での評価に、返却する二つのリストの合計ビット長を加えた。いずれも統合定理から導かれ、統合定理の証明には使われない。

| 保証 | 内容 |
|---|---|
| 入力 | 重みは任意の実数。平行辺、孤立点、頂点数の不一致、空入力を許す |
| 第 1 の答え | 完全解が存在しない場合に限り `none`、存在すれば元の辺レコードから成る最小費用完全マッチング |
| 第 2 の答え | 空集合も含む本数自由の最大重みマッチング |
| 操作数 | $T\le C(1+m^{1+\varepsilon})$。$m$ は元の辺レコード数 |
| 算術記録 | 高々 $3T$ 個の値。数値命令の引数と結果、比較の引数、配列の添字、ループカウンタを含む |
| 有理入力 | 実数に埋め込んで同じプログラムを実行すると、答えは有理数上の最適解を埋め込んだものになる。全記録を一つの有理数列で表せる |
| ビット長 | 入力の二進長を $B$ とし、各既約分数の符号 1 ビットと分子の絶対値・正分母の桁数を合計する。一値は $C(B+1)^{10}$ 以下。出現回数どおりに加えた算術記録全体は $C(B+1)^{11}$ 以下 |

返すデータの長さも数える。自然数の二進桁数を $d$ とし、$d-1$ 個の 1 と一つの 0 を置いてから $d$ 桁を並べる。一辺ごとにリストの継続を表す 1 と重みの符号 1 ビットを加え、リストの最後に 0 を置く。完全解の有無にも 1 ビットを使う。どちらのリストも元辺を重複して含まないから、元入力から左右の頂点数の分を除いて、二倍した量で各リストの辺の分を抑えられる。従って合計で $4(B-2)+3\le4B$ ビットである。`outputBits` はこの長さである。プログラムの出力型は二つの辺リストの組で、前者は省略可能である。直列化の時間は扱わない。

入力長の式は [`Bits.inputBits`](../../BitBound/Input.lean) にある。左右の大きさ、辺番号、両端点、既約分子の絶対値と正分母の二進桁数、重みごとの符号 1 ビットをすべて数え、零も 1 桁とする。上の合計は証明用の数値記録の長さで、実行時に履歴を記録する必要はない。ビット計算量や浮動小数点の誤差を評価したものではない。

## プログラムと上界の対応

[プランの定義](../../Near/Family.lean#L17) では動的手続きの段数を $H=16k$、一期間の長さを定めるパラメータを $J=96k$、費用の指数を $p=4k$ と置く。固定した $k$ ごとに $T^p\le A_k(m+1)^{p+1}$ を証明する。$k\ge3$ かつ $p\varepsilon\ge1$ と選べば主定理の操作数が得られる。

有理入力について $X=\max(B+1,T)$ と置く。[`trace_bits`](../../BinaryNear/Main.lean#L224) は一値を $(4\cdot4^9+3)X^9$ ビット、全記録を $3(4\cdot4^9+3)X^{10}$ ビットで抑える。$m\le B$ かつ $p\ge10$ なので、[`lift_power`](../../BinaryNear/Main.lean#L239) によって $a=9,10$ のそれぞれで $X^a\le(A_k+1)^a(B+1)^{a+1}$ となる。これが主定理の 10 次と 11 次の由来である。

* 外側で鏡像グラフを作り、実行可能な単純グラフに帰着する。絞り込み後に既知の完全解が消えても、初期利得は仮の対角辺の走査だけで作れる。この走査は辺集合を増やさない。
* 主定理では元費用の縮約後、各回の補助費用を 0 と 1 だけで作る。短い閉路の中で指定した一辺だけを区別すれば足りる。価格差の等式は、完全解が使わない残存辺にも成立する。判定のたびに個々の辺を調べ、成分の併合や一意な解の復元も課金する。
* 同じ二値費用の構成の $k\ge1$ 版は [`WM.weighted_bipartite_matching_binary_isolation`](../../BinaryNear/Main.lean#L61)。一値に対して 18 次の上界を与える。日本語詳細版の付録 E の [`WM.weighted_bipartite_matching_near_linear`](../../Near/Main.lean#L61) は小さな素数の逆数を使う二回法で、同じ形式の 18 次上界を持つ。主定理のプログラムは素数列挙や二回法を呼ばない。

## どこで何を数えたか

[証明索引](../../NearProofIndex.html) は展開後に最近のブラウザでオフライン閲覧できる。リンクはソースの参照関係を読むためのものであり、証明の検査は Lean が行う。

| 読む順 | Lean ファイルと役割 |
|---|---|
| 計算モデル | [Code](../../WeightedMatching/Code.lean) に基本演算と純粋なプログラム、[RAM.Code](../../WeightedMatching/RAM/Code.lean) に一セルの読書きと状態付き実行、[Trace](../../BitBound/Trace.lean) に算術記録 |
| 二つの目的 | [Driver](../../Near/Driver.lean) の `P.both` と `both_spec`、[Free](../../Near/Free.lean) の前処理・復元、[Adjust](../../Near/Adjust.lean) の本数優先への変換 |
| サイズ判定 | [Dispatch](../../BinaryNear/Dispatch.lean) の `P.choose`、[Test](../../Near/Test.lean) の `safe`、`passes_eventually`、`P.test_time`、[Quick](../../BinaryNear/Quick.lean) の `P.quick_time` |
| 一回の縮約 | [Seed](../../Near/Seed.lean)、[Family](../../Near/Family.lean)、[Tight](../../BinaryNear/Tight.lean)、[Reduce](../../BinaryNear/Reduce.lean) の `P.certified` |
| テストと併合 | [TrialCode](../../BinaryNear/TrialCode.lean) と [UnionCode](../../BinaryNear/UnionCode.lean) でコスト付き構文と費用、[Sparse](../../BinaryNear/Sparse.lean) と [Merge](../../BinaryNear/Merge.lean) で減少率 |
| 復元 | [PeelCode](../../Near/PeelCode.lean) と [Restore](../../Near/Restore.lean) で列の隣接リストと次数一の行を管理し、元レコードを取り出す |
| 全費用 | [Account](../../Near/Account.lean) の `cost_bound` と [Process](../../BinaryNear/Process.lean) の `P.solve_time` から [Time](../../BinaryNear/Time.lean) の `uniform`、`program_spec` へ |
| 数値の大きさ | [Certified](../../BinaryNear/Certified.lean) で同じ構文の `SafeM` を得る。[Invariance](../../Near/Trace/Invariance.lean) で初期配列への依存を除き、[Main](../../BinaryNear/Main.lean#L224) の `trace_bits` と `lift_power` で上界を導く |

基本命令は重みと添字の演算・比較、参照の構築や取出しなどに限られる。除算は零判定と、零を返すか通常の除算を行う操作とを合わせて 2 操作とする。プログラムには任意の数学関数を呼ぶ命令、行列積、辞書検索、一括比較、作業配列全体の初期化はない。実数を使う `noncomputable` な意味論と、実行可能な命令を指定する構文を分け、命令の評価結果から正当性と費用を証明する。

## 再現手順

Bash、Git、[elan](https://github.com/leanprover/elan) を用意し、リポジトリのルートで次の二行を実行する。[lean-toolchain](../../lean-toolchain) は Lean 4.24.0 を指定し、[lake-manifest.json](../../lake-manifest.json) は依存関係の版を固定する。初回は依存パッケージの取得にネットワーク接続が必要である。必要な外部依存がすでにビルド済みならキャッシュの取得は省ける。

~~~sh
bash scripts/cache.sh
bash verify-binary.sh
~~~

[検証スクリプト](../../verify-binary.sh) は `BinaryNear` をビルドし、[主定理と補題の型・公理依存](../../Tests/BinaryAudit.lean)、入力と出力、異なる端点対による上界、サイズによる分岐を順に確認してから、カーネルで証明を再検査する。成功したときの [記録](binary-kernel.txt) の最終行は次の通りである。

~~~text
Kernel replay passed for WM.weighted_bipartite_matching_strong. Axioms #[propext, Classical.choice, Quot.sound]
~~~

以下は目的に応じて追加で実行できる。Python の補助検査には Python 3.9 以上を使う。

| コマンド | 検査対象 |
|---|---|
| `sha256sum --check --quiet SHA256SUMS` | PDF や索引などを再生成する前の配布ファイル全体 |
| `sha256sum --check --quiet PROOF-SHA256SUMS` | [証明ソースと検証用ファイル](../../PROOF-SHA256SUMS) |
| `python3 scripts/verify-versions.py` | 外部依存取得後の Lean の版、各 Git 依存のリビジョン、追跡対象ファイルの変更の有無 |
| [`bash verify-near.sh`](../../verify-near.sh) | 日本語詳細版の付録 E の二回法 |
| [`bash verify-examples.sh`](../../verify-examples.sh) | 有理入力の実行と二値費用の独立した実験 |

実際に用いた Lean、Lake、九つの外部依存の版は [versions.txt](versions.txt) にある。従来の証明の [ファイル一覧とハッシュ](upstream-proof.sha256) も保存した。

### 索引と日本語 PDF の再生成

配布済みの索引と日本語 PDF を作り直すときだけ以下を使う。索引の作成には両方の Lean ライブラリを先にビルドし、[Tools/Index.lean](../../Tools/Index.lean) が出力する宣言名と参照先の表を使う。HTML 内にソースを含むので、閲覧時の通信は不要である。PDF 用には Pandoc、Node.js、KaTeX、Playwright、Chromium、Noto Serif CJK JP と Noto Sans CJK JP が必要である。`require` が KaTeX と Playwright を見つけられるようにし、Chromium の実行ファイルの位置が異なる場合は `CHROMIUM` にパスを指定する。

~~~sh
lake build BinaryNear Near
lake env lean --run Tools/Index.lean > /tmp/weighted-matching-refs.tsv
python3 scripts/proof-index-near.py /tmp/weighted-matching-refs.tsv
node scripts/render-near.cjs --short
node scripts/render-near.cjs
~~~

マニフェストは配布ファイル用である。PDF は生成日時やフォントが変わると同じ原稿からでもバイト列が変わる。再生成にはコピーを使うとよい。

## 検証記録

参照用の検査では、同じソースを二つのディレクトリでビルドした。後者には `.lake/packages` の外部依存を用意し、プロジェクト自身の `.lake/build` を持ち込まずに `lake build BinaryNear Near` を実行した。[ビルド記録](build.txt) の最終行は 2,610 ジョブの成功を示す。

最終ソースで[再ビルド](rebuild.txt)し、二通りの構成で必要なプロジェクトのコンパイル済みファイル `.olean` 全 712 個が二つのディレクトリでバイト単位で一致することを確認した。照合用の [compiled.sha256](compiled.sha256) はこの環境での記録である。異なる版や環境ではバイト列が異なることがある。証明そのものは以下のカーネル検査で確認できる。

元の版を含む[既定ターゲットのビルド](default.txt)も 2,620 ジョブで完了した。元の `Audit.lean`、引数なしの `Tools/Replay.lean`、`Tests/Checks.lean` を改めて実行し、それぞれ元の記録 [audit.txt](../audit.txt)、[replay.txt](../replay.txt)、[checks.txt](../checks.txt) と一致した。

以下の二つの確認をそれぞれの構成で行った。

1. `#check` と `#print axioms` で定理の型と公理依存を確認した。主定理の利用する公理は `propext`、`Classical.choice`、`Quot.sound` である。`sorryAx` や追加した公理への依存はない。
2. [Tools/Replay.lean](../../Tools/Replay.lean) が依存する外部モジュールだけを読み直し、`Lean.Kernel.Environment.addDeclCore` により、プロジェクトの論理宣言を依存順でカーネルに再投入した。型と値、およびカーネルが再生成した構成子と再帰子を照合した。メタプログラムの `BitBound.Proof` と `Near.Proof`、`unsafe` と `partial` の宣言は主定理の依存先にないことを確認した上で除外している。Lean 本体や外部パッケージの宣言はこの再検査の対象に含めない。

| 確認項目 | 主定理の二値費用 | 日本語詳細版の二回法 |
|---|---:|---:|
| 読み込まれたプロジェクトのモジュール数 | 704 | 694 |
| カーネルに再投入した宣言数 | 19,596 | 19,203 |
| 対象の統合定理から参照するプロジェクト宣言数 | 15,439 | 15,154 |
| その宣言が属するモジュール数 | 664 | 654 |
| 型と公理依存 | [主定理](binary-audit.txt) | [二回法](near-audit.txt) |
| 再検査の出力 | [主定理](binary-kernel.txt) | [二回法](near-kernel.txt) |
| 宣言ごとの依存記録 | [主定理](binary-dependencies.tsv) | [二回法](near-dependencies.tsv) |

TSV はモジュール名、宣言名、対象定理から参照されるかの順で、ヘッダはない。`false` の宣言も再検査対象である。例えば `WM.BinaryNear.binary_costs` は任意のテストの係数が 0 または 1 であるという独立の補題である。主定理がこの補題を呼ばなくても、カーネルの再検査と公理の確認に含めている。両方のライブラリをビルドした後に TSV を再生成するには次を実行する。各回の出力ファイル名は同じなのでその都度コピーする。

~~~sh
lake env lean --run Tools/Replay.lean --binary --dependencies
cp dependencies.tsv binary-dependencies.tsv
lake env lean --run Tools/Replay.lean --near --dependencies
cp dependencies.tsv near-dependencies.tsv
~~~

## 統合定理以外の確認

* [入力と出力](interface.txt) では [Tests/Interface.lean](../../Tests/Interface.lean) の `edge_list` と `rational_run` の公理依存を確認した。
* [端点対と頂点数による評価](support.txt) では [Tests/Support.lean](../../Tests/Support.lean#L216) の `BySupport.both_scales` を確認した。$d$ を異なる端点対の数とする。二回の `MinSimple` の入力はそれぞれ $4d$ 辺以下で、二回の費用を合わせて $x$ とすると $T\le x+11000(m+1)$、$x^{4k}\le A'_k(d+1)^{4k+1}$ である。`uniform` は $4k\delta\ge1$ なら $T=O_k(1+m+d^{1+\delta})$ を与える。$d\le\min(m,n)^2$ だから $2k\varepsilon\ge1$ なら $\delta=\varepsilon/2$ として $O_k(1+m\min(m,n)^\varepsilon)$ も得る。$\varepsilon=1/2$ は全ての $k\ge1$ で使える。
* [サイズによる分岐](branches.txt) では [Tests/Branches.lean](../../Tests/Branches.lean) の三つの定理を確認した。`filtering` は十分大きい共通の $L$ に対する一回の縮約の両条件と時間を証明する。`both` と `unbounded` は、両方の最適化でこの分岐を使う元入力がいくらでも大きく取れることを示す。
* [小規模入力の実行記録](examples.txt) は [Tests/BinaryChecks.lean](../../Tests/BinaryChecks.lean) による。実数上で $4m\le2^{7600}$ のとき未使用の分岐を省略しても、`Cmd.run` の結果が最終作業配列と操作数まで等しいことを証明した。対応する有理数版を 786 入力、$k=1,3$、二種類の初期配列の全組合せで計 3,144 回実行し、全列挙と照合した。
* [二値費用による絞り込みの実験](isolation.txt) は [Tests/Isolation.py](../../Tests/Isolation.py) による。262,420 グラフ中 237,313 グラフが実行可能であった。縮約は全列挙と価格計算に置き換えた。14,003 件の絞り込みで最適性と一意性を確認し、森の辺の削除を伴う場合も検査した。

大規模分岐の漸近上界を支えるのは Lean の一般証明である。上記の実行検査から時間の指数を外挿していない。`Tests/` はプログラム本体にも統合定理の証明にもインポートされない。
