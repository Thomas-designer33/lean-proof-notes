# Lean 4 Proof Notes · 证明笔记

**James Junhao Zhang** · Project initiator and publisher · 项目发起与发布

Proof development, Lean 4 formalization and bilingual notes by OpenAI Codex.

[逐篇索引 · Index](INDEX.md) · [中文网站](https://power-series-lean-notes.sparseridge256.chatgpt.site/library.html) · [English site](https://power-series-lean-notes.sparseridge256.chatgpt.site/library-en.html) · [复核说明 · Reproduce](REPRODUCE.md)

These **236 notes** explore sequences, combinatorics, number theory and analysis. Each directory in [proofs](proofs/README.md) contains a self-contained source project, the statement and argument in Chinese and English, and a record of the checks on the named declarations. The Lean toolchain and library dependencies are downloaded separately.

本集收录 **236 篇双语笔记**。证明推导、Lean 4 形式化及中英文说明由 OpenAI Codex 完成。每篇列出题源和适用范围，包含一般性证明、反例、同题续篇、已有结果的独立形式化和推广。篇数不能用来推算首次解决的开放问题数。笔记未经同行评议，不主张首证优先权。

## Three ways into the collection · 三篇选读

| Note | Idea | 中文 | English | Lean |
| ---: | --- | --- | --- | --- |
| 160 | A fixed sum of squares forces the smallest balanced permutation. | [平方和与平衡数](proofs/BalanceMoment/证明.md) | [Balanced digits](proofs/BalanceMoment/Proof.md) | [IsLeast](proofs/BalanceMoment/BalanceMoment.lean) |
| 125 | Descent classifies the eventual cycles of a binary sorting map. | [最终循环](proofs/BitDescent/证明.md) | [Three-cycles](proofs/BitDescent/Proof.md) | [BitDescent](proofs/BitDescent/BitDescent.lean) |
| 53 | A missing convergence hypothesis at roots of unity leads to an exact criterion. | [形式收敛](proofs/RootExpansion/证明.md) | [Roots of unity](proofs/RootExpansion/Proof.md) | [RootExpansion](proofs/RootExpansion/RootExpansion.lean) |

## What was checked · 核验范围

The collection has **237 distinct primary or supplementary source modules**, including [RealBound](proofs/A403651/RealBound.lean). Copies of supporting modules are included where needed to build one project on its own. Local records cover strict Lean 4.37.1 elaboration, declaration export, kernel replay and a separate Nanoda check. An axiom report names the declarations inspected. An exported dependency count is not a count of new theorems.

The proofs establish the formal statements present in the sources. Some start from a cited identity or counting formula. Some test an empirical observation in a comment on a sequence. The notes cite previous work and specify these distinctions. They have not been peer reviewed and make no priority claim. Five AI reviewers divided the initial 168 notes into groups and cross-checked Note 160. Their review covered the statements, supporting arguments and existing records.

## Quick check · 快速核对

```sh
python scripts/verify.py
```

This checks integrity using Python 3.9 or later. To rerun Lean, see the [reproduction guide](REPRODUCE.md). The [website bundle](https://power-series-lean-notes.sparseridge256.chatgpt.site/LeanProofs.zip) tracks the current edition. For a fixed version, use this commit's [source manifest](proofs/SHA256SUMS.txt) and files.

这一版本的工程合包 SHA-256 为 `2205046468e165a0fb86f9ea55101c35676ce95285ca2d980851720ff9d453cc`。网站下载链接随版本更新，需要固定版本时请使用对应的 Git 提交。题目来源与参考文献的署名见各篇末节。
