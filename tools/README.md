# Computational tools (NOT part of the proof kernel)

All results here are COMPUTATIONAL evidence, not Lean-certified.

- `short_cycle_study.cpp` (`g++ -O2 -o study short_cycle_study.cpp && ./study`):
  exhaustive first-crossing search for positive B-cycles of period <= 10 with exponent cap d <= 17
  (566,167,728 nodes, about 3 s). Reports the largest FC bound on a cycle minimum (14).
  The pruning rests on Lean-certified facts (cycle_exponent_le_17, first_crossing_exists,
  crossing_minimum_bound); the enumeration itself is unverified. Its class-count column was never
  validated; use only the bound column.
- `refined_drift_study.py`: expected log2 drift under geometric(1/2) valuations, certificate coverage.
  NOTE: it stops orbits at 1. `certificate_after_reaching_one.py` continues them and shows both
  certificates fire for every start (consistent with the certified UFT <-> FDC equivalences).
- `finite_memory_residue_graph.py`: max cycle mean of the mod-2^M residue graph (1.273 = log2(29/12)
  for M = 3..10), the computational shadow of the certified no_finite_memory_potential.
