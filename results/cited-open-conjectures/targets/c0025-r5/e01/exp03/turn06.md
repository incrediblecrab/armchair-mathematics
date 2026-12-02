REPORT:

**None of the three Fischer actions is a counterexample.** In each case \(325D-89|G|\) is strictly positive. The ordinary character tables were unavailable, so these are **exact lower bounds**, not exact derangement counts or zero-column lists.

| Coset action | Degree | Certified \(\delta(G)\ge\) | Certified \(325D-89|G|\ge\) |
|---|---:|---:|---:|
| \(\mathrm{Fi}_{22}/(2.\mathrm{PSU}_6(2))\) | 3,510 | \(199/720\) | \(53\,353\,114\,214\,400\) |
| \(\mathrm{Fi}_{23}/(2.\mathrm{Fi}_{22})\) | 31,671 | \(61/220\) | \(4\,554\,183\,027\,076\,300\,800\) |
| \(\mathrm{Fi}_{24}'/\mathrm{Fi}_{23}\) | 306,936 | \(7457/27216\) | \(60\,002\,301\,133\,783\,469\,260\,800\) |

The certificate uses fixed-point counts directly. Write \(F_i\) for the count for a uniform element of \(\mathrm{Fi}_i\) (using \(\mathrm{Fi}_{24}'\) for \(i=24\)), and \(X_i\) for the count for a uniform point-stabilizer element. Double-counting fixed points gives \(\mathbb E[F_i b(F_i)]=\mathbb E[b(X_i)]\), hence \(\delta_i=1-\mathbb E[1/X_i]\). In the Fischer chain, the commuting neighbors carry the preceding action, so \(X_{i+1}\ge 1+F_i\) and \(\delta_{i+1}\ge\mathbb E[1/(1+X_i)]\). This uses the specified coset action even for \(\mathrm{Fi}_{24}'\), whose distinguished involutions are outer.

For the first two bounds, let \(f\) count fixed points on the 693 commuting neighbors in the \(\mathrm{Fi}_{22}\) action. This unitary line action has \(\mathbb Ef=1\) and \(\mathbb Ef^2=3\). The exact unitary class calculation found disjoint order-10 and order-18 families with \(f=1\) of total mass \(a=1/10+1/9=19/90\). Taking the tangent to \(1/(1+f)\) at \(f=3\) and retaining its surplus at \(f=1\) gives \(\delta_{22}\ge\mathbb E[f/(1+f)]\ge 1/4+a/8\). The projective order-11 family has mass \(2/11\); both lifts have \(X_{22}=1\), since neither distinct-pair stabilizer has order divisible by 11. Using \(1/(1+x)\ge(8-x)/20\) for positive integers \(x\), with surplus \(3/20\) at \(x=1\), gives \(\delta_{23}\ge 1/4+(3/20)(2/11)\).

For the last bound, write \(X_{23}=1+F_{22}+y\), where \(y\) counts fixed noncommuting neighbors. They come in pairs, so \(y\) is even. The loss from replacing \(1/(1+X_{23})\) by \(1/(2+F_{22})\) is at most \(y/((2+F_{22})(4+F_{22}))\). Weighting by \(y\) passes to the noncommuting-pair stabilizer \(\Omega_7(3)\). Its action on the 351 common neighbors has subdegrees \(1,126,224\); its fixed count \(h\) thus has first two moments \(1,3\). Size-biased Jensen applied to the convex function \(2/(h+2)-1/(h+4)\) bounds the expected loss by \(13/140\). The unitary calculation also gives a projective order-7 family of mass \(1/7\) with \(f=0\); half its lifts have order 7 and fix at least three points since \(3510\equiv3\pmod7\). Retaining that contribution gives
\[
\delta_{24}\ \ge\
\frac12\left(1-\frac5{18}+\frac{a}{108}+\frac1{105}\right)-\frac{13}{140}
=\frac{7457}{27216}
=\frac{89}{325}+\frac{1301}{8845200}.
\]

Keeping the full fixed-point distributions strengthened the three lower bounds to approximately \(0.33274,\ 0.28599,\ 0.28682\), respectively. The exact comparisons rule out this hypothesis; they do not settle Question 2.24 for other actions.
