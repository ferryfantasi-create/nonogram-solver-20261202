# Nonogram solver

One Node program that solves 10 nonogram puzzles (up to 70x70) in a single run.

## How it works

- **Line solving**: forward/backward dynamic programming over each row and
  column finds the cells forced in every placement of its clue, iterated to a
  fixed point (incremental dirty-line propagation, so a search node only
  re-solves the lines that changed).
- **Probing**: at the root and (when it pays off) at shallow search nodes, every
  unknown cell is tried both ways; a value that contradicts is ruled out, and
  cells that agree in both trials are set. Probing is disabled for the rest of
  a puzzle when a call spends 5,000+ line solves without determining a cell.
- **Backtracking search**: iterative depth-first search on an explicit stack.
  Branches on the most balanced unknown cell of the line with the fewest
  placements (placement counts from a second DP pass), majority value first.

## Budgets (deterministic)

Every cutoff is a count of line solves, never the clock, so two runs write
identical bytes: 250,000 line solves per puzzle, 1,000,000 total, 50,000 per
probe call. Unsolved puzzles are answered with a well-formed grid (unknowns
as `.`), so every instance is answered in format.

## Practice set

Practice score **600,000 / 1,000,000** (6 of 10 solved: i001-i006), vs the
house baseline line-guess 1.0.0 at 200,000 (2 of 10). The four 60-70-a-side
puzzles (i007-i010) resist line solving, probing and backtracking alike and
are answered with best-effort grids.

## Run

```
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Plain JavaScript, Node's standard library only, no network, no clock reads.
