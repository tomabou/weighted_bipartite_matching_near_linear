# 二値費用による重み付き二部マッチングの強多項式 $O_\varepsilon(m^{1+\varepsilon})$ 法

**Kazuki Matoya** · [英語論文](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean の主定理](BinaryNear/Main.lean#L312) · [検証手順](verification/near/README.ja.md) · [English](README.md)

[7 ページの証明](docs/short-proof.ja.pdf)で全体の流れを、[詳細版](docs/near-linear.ja.pdf)で補題の条件と個々の操作数を確認できます。[論文と証明の対応表](docs/proof-map.md)と、ダウンロードしてオフラインで開ける[証明索引](NearProofIndex.html)もあります。

## 結果

任意の固定した $\varepsilon>0$ に対し、決定的なプログラムと定数 $C_\varepsilon$ を入力に先立って選びます。入力は左右の頂点数と、番号・両端点・実重みを持つ $m$ 本の辺です。平行辺、孤立点、重みの同点、負の重み、左右の頂点数の不一致、空入力を許します。辺番号は一意で、両端点はそれぞれの範囲に収まるものとします。

| 返すもの | 保証 |
|---|---|
| 最小費用完全マッチング | 存在すれば元の辺レコードから最適解を返し、存在しない場合に限って `none` を返します。 |
| 最大重みマッチング | 辺数を固定せず、空マッチングを含めて総重みを最大にします。 |

[`WM.weighted_bipartite_matching_strong`](BinaryNear/Main.lean#L312) は、同じ[コスト付きプログラム](BinaryNear/Time.lean#L55)の実行に対して以下を証明します。

- 操作数は $T\le C_\varepsilon(1+m^{1+\varepsilon})$ です。重みの大きさや最適値と次善値の差に依存しません。
- 答え、操作数、順序付きの算術記録は、作業配列の初期値に依存しません。
- 有理入力の二進長を $B$ とします。算術記録には高々 $3T$ 個の数が現れます。既約分子の絶対値、正の分母、符号の合計は一つにつき $C_\varepsilon(B+1)^{10}$ ビット以下、出現回数どおりに足した合計は $C_\varepsilon(B+1)^{11}$ ビット以下です。
- [有理数上の系](Tests/Interface.lean#L162)では、返す二つの解を合わせた符号長が $4B$ ビット以下であることも示します。

厳密な四則演算・比較、添字演算、配列一要素の読み書き、参照の操作を数えます。探索や辞書の操作は基本命令に分解して課金します。ビット単位での実行時間や浮動小数点の丸め誤差は扱いません。

## 前論文からの変更

[前論文](https://hexagonmath.org/2612.05948v2)では重み付きの絞り込みの前後に、重みなし完全マッチングの探索を行っていました。初期化には需要だけを使えばよく、最初の探索を省けます。最後の探索には、どの完全解も使わない辺を含め、生き残った全辺で費用が価格差になることを使います。森の辺を費用ゼロに保ち、他の辺に二値費用を付けて絞り込むと、生き残った森を縮めたグラフから短い閉路が消えます。併合後には森の外の辺が一巡前の 4 分の 3 以下になります。

深さのパラメータを $k\ge3$、$4k\varepsilon\ge1$ と選ぶと、同じ実行について $T^{4k}\le A_k(m+1)^{4k+1}$ が成り立ちます。[平行辺に関する系](Tests/Support.lean#L156)では、異なる端点対の数を $d$ として $O_k(1+m+d^{1+\varepsilon})$ も得ています。

定数は非常に大きく、単純化後の実行可能なグラフが $2^{7600}$ 辺以下なら増加路法の分岐を使います。[分岐の証明](Tests/Branches.lean)は、二つの目的がともに大規模分岐を通る入力をいくらでも大きく取れることを示します。

## 検証

Git、Bash と [elan](https://github.com/leanprover/elan) を用意し、リポジトリのルートで実行します。初回の依存関係取得にはネットワーク接続を使います。Lean 4.24.0 と mathlib v4.24.0 を固定しています。

~~~sh
bash scripts/cache.sh
bash verify-binary.sh
~~~

[カーネルへの再投入記録](verification/near/binary-kernel.txt)では 19,596 宣言を検査しました。主定理が参照するプロジェクト内の宣言は 664 モジュールの 15,439 件で、使用公理は `propext`、`Classical.choice`、`Quot.sound` です。詳しい範囲は[検証ガイド](verification/near/README.ja.md)を参照してください。

| 補助コマンド | 対象 |
|---|---|
| `sha256sum --check --quiet SHA256SUMS` | PDF を再生成する前の配布物全体 |
| `sha256sum --check --quiet PROOF-SHA256SUMS` | 論文にハッシュを記載した証明の入力 |
| `bash verify-examples.sh` | 小規模な有理入力と二値テストの補助実験 |
| `bash verify-near.sh` | 日本語詳細版の付録 E にある素数の逆数を使う別構成 |
| `bash verify.sh` | 前論文の定理 |
| `bash scripts/paper.sh` | 英語論文のビルド |

[元リポジトリの版 d7a6045](https://github.com/tomabou/bi_matching_strong/tree/d7a60450574ab857397865a1bceada6787fdeb0a)から `WeightedMatching/` と `BitBound/` を引き継ぎ、`Near/` と `BinaryNear/` に今回の証明を収めています。引用情報は [CITATION.cff](CITATION.cff) にあります。AI の利用範囲は英語論文の末尾に記載しています。
