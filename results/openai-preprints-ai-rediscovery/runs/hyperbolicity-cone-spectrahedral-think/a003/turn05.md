REPORT: Neither `answer_P` nor `answer_notP` was proved. Two necessary conditions compiled without `sorry`.

1. `graph_denominator_dvd_complementary_det`: if \(a\ne0\), \(a,b\) are relatively prime, and \(az+b\) divides the determinant of \(\begin{pmatrix}zI+U&V\\T&W\end{pmatrix}\), then \(a\mid\det W\). The denominator thus constrains a specific minor, not just the full determinant.
2. `graph_kernel_rayleigh_identity`: let \(u,v\) be left and right kernel vectors of \(aM-bZ\). For any derivation \(D\) with \(DZ=0\),
   \[
   a^2u^\top(DM)v=(a\,Db-b\,Da)\,u^\top Zv.
   \]
   No simple-root or one-dimensional-kernel assumption is needed.

For a multiaffine candidate \(p=az+b\), taking \(D=\partial_i\) makes \(a\,Db-b\,Da\) exactly the Rayleigh difference \(\partial_zp\,\partial_i p-p\,\partial_z\partial_i p\). The next test is whether the Vámos Rayleigh differences can satisfy these identities **simultaneously**: for fixed \(z\), every other coefficient matrix must restrict to the same kernel with its prescribed scalar multiple of the \(Z\)-form, wherever \(a\ne0\). No incompatibility valid for arbitrary pencil size and determinant multiplier was established.
