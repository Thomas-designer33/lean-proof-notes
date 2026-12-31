# Checking a proof · 复核说明

Use the [Lean 4.37.1 release](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with Git. Each project has its own `lean-toolchain` file. The [Lean toolchain notes](https://github.com/leanprover/lean-action#readme) describe the bundled exporter and Nanoda on this release line. For the full check, put the distribution’s `bin` directory on your path so that `lean`, `lake`, `leanexport`, `leanchecker` and `nanoda_bin` come from the same toolchain.

每篇均可单独解压复核。使用 Lean 4.37.1 发行版和 Git。完整复核时，将该发行版的 `bin` 目录放在命令搜索路径前面。先用 `lean --version` 确认版本。在 PowerShell 中执行二进制重定向请使用 7.4 及以上版本，也可以使用 POSIX shell。

## A small example · 无需 mathlib 的例子

From the repository root, the following checks the first proof directly. The second note, `A401850`, also needs only Lean. Return to the repository root before trying the next example.

```sh
cd proofs/A393170
lean -j14 -DwarningAsError=true A393170.lean
```

## A proof using mathlib · 使用 mathlib 的例子

The nine-digit balance problem is [Note 160](proofs/BalanceMoment/Proof.md). Each Lake project includes a manifest and a pinned mathlib commit. The first build may download several gigabytes. Use the commands inside the selected project, so that Lake sees its own manifest. The shipped manifest records the checked dependency revisions. If you use `lake update` to fetch them, check that the pinned revisions remain the same.

第 160 篇用一个平方和恒等式证明九位数的最小性。工程各自独立，首次运行可能要下载数 GB 的依赖。建议只构建准备阅读的工程。若使用 `lake update` 获取依赖，请核对版本与随附的清单一致。

```sh
cd proofs/BalanceMoment
lake build +BalanceMoment:olean
lake env lean -j14 -DwarningAsError=true BalanceMoment.lean
```

## Replay · 内核重放和独立检查

Each [verification record](proofs/BalanceMoment/verification.txt) includes the exact commands and declaration names for that module. Follow the four commands in the record after building its local dependencies. Use a POSIX shell or PowerShell 7.4 or later for binary redirection.

1. Lean elaborates the source with warnings treated as errors.
2. `leanexport` exports the selected declarations and their dependencies.
3. `leanchecker --from-export` replays the export in the Lean kernel.
4. `nanoda_bin` checks the export independently with an explicit axiom policy.

逐篇的 `verification.txt` 给出命令和导出的声明名。先严格编译，再导出声明与依赖，用 Lean 内核重放，最后用 Nanoda 独立复核。允许的公理只有 `propext`、`Classical.choice` 和 `Quot.sound`。不同项目的依赖可能重叠。导出顺序不同也可能产生不同的导出文件摘要。第 3 篇另有 [RealBound 的说明](proofs/A403651/Reproduce.md)。

## File integrity · 文件一致性

```sh
python scripts/verify.py
```

Run this command at the repository root with Python 3.9 or later. It verifies every entry in [the manifest](proofs/SHA256SUMS.txt), checks the recorded source digests and axiom settings, and compares repeated copies of dependency modules. It reads existing records. It does not run Lean. The local verification used pinned dependency checkouts. A fresh network installation of every independent project has not been tested.

这个命令只核对清单、源码和已有记录的一致性。重新验证定理请运行上面的 Lean 命令。本地验证使用固定版本的依赖，未在全新机器上逐项联网安装全部工程。
