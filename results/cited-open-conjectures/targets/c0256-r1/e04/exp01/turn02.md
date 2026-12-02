REPORT:

The alternating-run family is ruled out at modulus 512. Across all **49,280 parameter choices**, not one odd mask had even one active unsigned step. For every mask and every \(1\le k\le128\), the exact bit test found an odd \(t\) with \(t,t+2k,t+4k\) all selected modulo 512.

| Odd count \(o\) | 161 | 162 | 163 | 164 | 165 | 166 | 167 | 168 | 169 | 170 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Parameter choices | 4352 | 4480 | 4608 | 4736 | 4864 | 4992 | 5120 | 5248 | 5376 | 5504 |
| Maximum active steps | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| Required for size 321 | 17 | 17 | 16 | 16 | 15 | 15 | 14 | 14 | 13 | 13 |

The exclusion follows directly from the cube definition. Write \(E=\{k:2k\in A\}\subseteq\mathbb Z_{256}\) and \(e=321-o\). The repeated cubes \(B_3(t,t,t)\) allow at most \(256-o\) odd indices in \(E\), so at least 65 indices in \(E\) are even. Their doubles’ preimages comprise at least 130 indices, at least \(e-126\) of which must belong to \(E\). Each such \(k\) has \(k,2k\in E\), so its unsigned step must be active: otherwise the selected \(t,t+2k,t+4k\) complete \(B_3(2k,2k,t)\). Each unsigned step accounts for at most two indices, giving the required counts above.

No mask survived to even-set completion. This excludes the specified family, not a counterexample elsewhere in \(\mathbb Z_{512}\).
