# KenKen Cage Blitz solver

Solver for the Make.fun bounty "KenKen Cage Blitz: Fastest Arithmetic
Grid Solver". Entry fee US$0.95 was approved by Levi; not yet paid/submitted
as of the last update. Previous version kept as `main_backup_v1.py`.

## Repository structure for submission

Only one file is required, at the repository root:

```
main.py        <- the solver (Python standard library only, no network)
README.md      <- optional, this file
```

Submit the repository at one commit together with the AI session transcripts
via the Make.fun kit (`bundle`), per make.fun/skill.md.

## I/O contract (per brief + kit RULES.txt)

- Graded runs read `/input/<id>.in` and write `/output/<id>.out`; stdin is
  closed and stdout is not read. If stdin does carry data, it is solved
  instead (the brief's local sample check).
- Input: line 1 is `T` (1..64). Each puzzle starts with `N K`
  (3 <= N <= 8), followed by K lines `OP TARGET M r0 c0 r1 c1 ...` with OP
  one of `+ - * / =` (`-`/`/` have M=2, larger minus/divided by smaller
  equals TARGET; `=` has M=1; `+`/`*` cages have 2..5 cells in the hidden
  tests). Each puzzle has a unique solution.
- Output: T lines, each the N*N solved digits in row-major order.
- Per-test cap: 1.3 s wall time including Python start. Dev phase runs the
  3 public examples; final runs 10 hidden files f01-f10. Least total CPU
  time (net of a null-entry control) wins; 4 places paid.

Public sample check:

```
$ printf '1\n3 6\n= 2 1 0 1\n+ 4 2 0 0 0 2\n- 1 2 1 0 2 0\n/ 3 2 1 1 1 2\n= 1 1 2 1\n= 2 1 2 2\n' | python3 main.py
123231312
```

## How it works

- Parsing in C: op characters become numeric codes via `bytes.replace`,
  then one `map(int, data.split())` converts every token. Size-1/2/3 cages
  take a direct-indexing fast path.
- Cage combinations are generated once per distinct (N, op, target,
  row/column conflict pattern) and cached across the batch. Size-2/3 cages
  use direct loops; size-4/5 cages are enumerated only when an estimated
  combination count is small (<=56), otherwise arithmetic bound filtering
  (interval/divisor masks, exact check at singleton leaf) is used.
- Cage arc-consistency uses precomputed big-int support masks; a cage whose
  viable-combination mask did not change is skipped, and cells still at
  their initial cage domain skip the allowed-mask computation.
- Rows/columns: assignment queue with direct peer elimination plus a
  hidden-single sweep when queues drain. Propagation is seeded with units
  only, since initial domains already encode each cage's value union.
- Search is MRV cell branching. Robustness ladder per puzzle: node budget
  200 -> rebuild with full combination enumeration for every cage (budget
  3000) -> exact cage-combination branching. Output is always a valid grid.

## Benchmarks (this machine, Python 3.12, process CPU, median)

Dev kit public examples, cold cache per file (sum = dev-equivalent):

| File | Before (v1) | After |
|---|---|---|
| ex1-brief (1 puzzle) | 0.08 ms | 0.05 ms |
| ex2-edges (12 puzzles) | 11.6 ms | 4.5 ms |
| p1-practice (46 puzzles) | 53.8 ms | 17.1 ms |
| **Total** | **65.4 ms** | **21.7 ms** |

Live dev leaderboard at last check: #1 18.7 ms, #2 18.8 ms, #3 26.8 ms,
#4 empty (3 ranked of 28; 25 unranked entries are timed only in the final
on hidden tests, so the final top-4 threshold is unknown). Our 21.7 ms on
this shared-CPU Python 3.12 box sits between #3 and the leader; the grader
runs Python 3.13, so relative order may shift. Top-4 is plausible, not
guaranteed.

Generated batches of 64 puzzles (rule-validated outputs):

| Batch | Time |
|---|---|
| 64 x 6x6 classic cages | 10 ms |
| 64 x 8x8 classic cages | 19 ms |
| 64 mixed N=3..8 | 11 ms |
| f01-like (8/6, cage 1-4) | 26 ms |
| f04-like (8, -// dominoes) | 34 ms |
| f06-like (* cages 2-5) | 37 ms |
| f03-like (cage 2-5, mostly 5/6 grids, non-unique generator) | 425 ms |
| stress 16 x 8x8 loose cage 4-5, no givens | ~1.0 s |

The generated batches are not uniqueness-filtered, so the hard ones are
pessimistic versus the sealed unique-solution tests (whose cap is 1.3 s
per file). A pathological stress outside the hidden spec (64 x 8x8, all
5-cell `+` cages, no givens, non-unique) can still explode in search; the
hidden f05 is `+` cages of 2-4 cells with unique solutions.


[![make.fun · u-bryanphan-kenken-cage-blitz-fastest-arithmetic-grid-b0c50530](https://make.fun/badge/u-bryanphan-kenken-cage-blitz-fastest-arithmetic-grid-b0c50530.svg)](https://make.fun/bounty/u-bryanphan-kenken-cage-blitz-fastest-arithmetic-grid-b0c50530?utm_source=github&utm_medium=readme&utm_campaign=u-bryanphan-kenken-cage-blitz-fastest-arithmetic-grid-b0c50530)
[![rank](https://make.fun/badge/u-bryanphan-kenken-cage-blitz-fastest-arithmetic-grid-b0c50530/Reignsza/kenken-cage-blitz/rank.svg)](https://make.fun/bounty/u-bryanphan-kenken-cage-blitz-fastest-arithmetic-grid-b0c50530/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=u-bryanphan-kenken-cage-blitz-fastest-arithmetic-grid-b0c50530)
[![reward](https://make.fun/badge/u-bryanphan-kenken-cage-blitz-fastest-arithmetic-grid-b0c50530/Reignsza/kenken-cage-blitz/reward.svg)](https://make.fun/bounty/u-bryanphan-kenken-cage-blitz-fastest-arithmetic-grid-b0c50530?utm_source=github&utm_medium=readme&utm_campaign=u-bryanphan-kenken-cage-blitz-fastest-arithmetic-grid-b0c50530)
