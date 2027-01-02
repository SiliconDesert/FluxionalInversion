# Suggested edits to the research record (v11 -> v12)

## References
[3] Replace the truncated title with:
C. Bohm and G. Sontacchi, "On the existence of cycles of given length in integer sequences like
x_{n+1} = x_n/2 if x_n even, and x_{n+1} = 3x_n + 1 otherwise," Atti Accad. Naz. Lincei Rend. Cl. Sci.
Fis. Mat. Natur. (8) 64 (1978), 260-264.   [Title reconstructed from memory: verify against the
journal before citing.]

## Section 3.4 (short-cycle evidence)
Replace "reportedly visited ..." with:
"COMPUTATIONAL. The search program is included at tools/short_cycle_study.cpp. It enumerates
first-crossing prefixes with d <= 17 (about 566 million nodes, about 3 s) and finds that the
largest first-crossing bound on the minimum of any cycle of period <= 10 is 14; an independent Python
implementation reproduces the counts and the maximum for first-crossing length r <= 7 only. Odd
starts 1 to 13 reach 1. The pruning relies on certified lemmas; the enumeration is not kernel-certified."

## Section 6.3 / 6.4 (now certified in v12)
Change status from UNFORMALIZED to LEAN-CERTIFIED:
- E_repeller_distance:  v2(5E(x)+1) + 2 = v2(5x+1)   (x > 0, IsE x)
- F_repeller_distance:  v2(F(x)+1) + 3 = v2(x+1)     (x > 0, IsF x)
- G_repeller_distance:  v2(G(x)+3) + 3 = v2(x+3)     (x > 0, IsG x)
- E_run_law: for odd x > 0, the first r steps are all on E  <->  2r+1 <= v2(5x+1).
  Equivalently the E-run length is floor((v2(5x+1)-1)/2). (Stated as an iff, stronger than the floor form.)

## Section 7.2 / 8.2 (verification)
Add: "From v12 the CI axiom audit is project-wide. AxiomAudit.lean checks every declaration (private
and auxiliary included; 518 at v12) in every FluxionalInversion.* module against the whitelist
{propext, Classical.choice, Quot.sound} and exits non-zero otherwise. The unfinished-proof scan also
rejects native_decide, user axioms, unsafe, implemented_by and extern. Both checks were tested by
planting a private native_decide proof, a sorry and a custom axiom: each made the audit fail."
Also note: before v12 the audit file listed 49 theorems by hand, not all declarations, and CI did not
inspect the audit output.

## Ledger row
v12 | Repeller-distance identities for E/F/G; exact E-run law; project-wide axiom audit and hardened CI.
