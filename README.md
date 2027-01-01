# Fluxional Inversion: Lean project

`lake build` passed on Lean 4.37.1 with the Mathlib commit pinned in `lakefile.toml`
(built from a local checkout of that commit; no `lake-manifest.json` included).

## Proved
- T, its piecewise forms, the four-cycle
- B agrees with E, F, G on their branches, for positive x (`BranchWords.lean`)
- Finite word realization with arbitrarily large realizers
- Off E, F, G one step of B descends, so FDC reduces to those branches (`Descent.lean`)
- `FluxionalDescent -> FluxionalInversionConjecture` (`Reduction.lean`)
- Eventually periodic E/F/G codes are negative rationals in the 2-adic integers, so no positive integer has one (`Periodic.lean`)
- Iterate and cycle identities for all branches, positive-cycle valuation, minimum bound (`Cycles.lean`)
- Non-descending orbit is eventually periodic or unbounded; first-crossing prefix constraints (`Dichotomy.lean`)
- Growth bound B x < 11x/4, max/min bound on cycles, exponent cap (d ≤ 17 for period ≤ 10) (`CycleCap.lean`)

## Not proved
- FluxionalDescent and the conjecture itself
- Anything in `PadicCoding.lean`, which is notes only and not imported
- The other research-record results (measure, dimension, density)
