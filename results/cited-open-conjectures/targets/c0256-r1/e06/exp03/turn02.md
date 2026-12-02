REPORT:

No counterexample exists in the specified tripling-orbit family. Of all **108,900** ordered word pairs, **12,976** failed the even-capacity test. The remaining **95,924** all had **zero active steps**, so none admitted a 641-point cube-free completion. No SAT instances remained.

The exclusion follows directly from repeated-generator cubes. Write \(J=\{j:2j+1\in A\}\) and \(E=\{k:2k\in A\}\) in \(\mathbb Z_{512}\). For every capacity survivor and every nonzero \(k\), the scan found some \(j,j+k,j+2k\in J\). Thus selecting both \(k,2k\in E\) would give the cube \(B_3(2j+1,2k,2k)\).

Yet every completion forces such a pair. Let \(e=641-|J|\) and let \(f\) count distinct evens forbidden by \(B_3(t,t,t)\) for selected odds \(t,3t\). All \(f\) bans hit odd indices of \(E\), so at least \(e-256+f\) selected indices are even. Each has two doubling preimages, giving
\[
|E\cap\{k:2k\in E\}|\ge 3e+2f-1024.
\]
The minimum of this lower bound over the 95,924 survivors was **153**. Since \(0\notin A\) in any cube-free completion, these are nonzero steps. The obstruction therefore rules out the entire family without relying on the logged active-step bounds; it does not settle the conjecture outside this family.
