I don’t know a published counterexample satisfying the stated hypotheses. From the pre-2026 literature, the quartic search has the strongest payoff: a certified Thue solve can exclude a fixed \((k,d)\) at **every** denominator. The Padé and logarithm methods give useful ways to narrow the other two searches, but neither a large cancellation nor a large partial quotient is a gain certificate.

1. **Repeated quartic defects — Tzanakis and de Weger, *On the practical solution of the Thue equation* (1989).** This is directly applicable: each of \(13,29,61,109\) is prime, so \(X^4-k\) is Eisenstein at \(k\). Solve the Thue equation for the **signed** seed defect \(d\), then filter the complete solution list for positivity and coprimality. There is also an independent integral-point route: every solution maps to
   \[
   (X,Y)=(kq^2,kqp^2),\qquad Y^2=X^3+kdX.
   \]
   In reverse, require \(X/k=q^2\) and \(Y/(kq)=p^2\), both positive integer squares. The second square test matters: Ljunggren’s classical \(U^2-2V^4=-1\) has the second positive solution \((239,13)\), but \(239\) is not a square. It is an example of a repeated Pell-type defect, not a diagonal quartic witness.

2. **Padé cancellation — Baker’s work on rational approximation to \(\sqrt[3]{2}\), and Chudnovsky’s *On the method of Thue–Siegel* (1983).** The relevant technique is to control the common divisor of the *specialized* binomial approximants. For the proposed search there is a cheap exact sieve beyond \(t\mid b_n\). With the integral scaling at each order, consecutive diagonal pairs satisfy
   \[
   A_nB_{n-1}-B_nA_{n-1}=C_nz^{2n-1}.
   \]
   Indeed, the left side vanishes to order \(2n-1\) by Padé agreement and has degree at most \(2n-1\). Set \(R_n=t^nA_n(u/t)\), \(S_n=t^nB_n(u/t)\). Homogenizing the identity gives \(\gcd(R_n,S_n)\mid C_nu^{2n-1}\), so the actual cancellation \(\gcd(tR_n,S_n)\) divides \(t|C_nu^{2n-1}|\). Thus for a prime outside \(tu\), its valuation in \(C_n\) bounds exactly how much cancellation it can supply. This targets the arithmetic feature the search needs rather than just the order of approximation.

3. **Prime-power radicands — Legendre’s convergent criterion and Laurent–Mignotte–Nesterenko’s bounds for two logarithms (1995).** For the finite box, Legendre is enough: under the proposed win bound, a reduced \(n/s\) must be a convergent of \(\log(p/q)/\log h\). Comparing \(p^b\) with \(h^a q^b\) makes the enumeration exact even at a very large partial quotient. For an extension *without* a degree cutoff, fix \((p,q,h)\). A win requires
   \[
   0<|s\log(p/q)-n\log h|
     =\log(1+|d|/M)
     <\frac{1}{pkq\,M^{1/3}}
     \le \frac{2^{-s/3}}{pkq}.
   \]
   The logarithms are independent: a positive power of the reduced noninteger \(p/q\) cannot be an integer power of \(h\). An explicit two-logarithm lower bound therefore gives an effective, though possibly very large, upper bound on \(s\) for each fixed \((p,q,h)\). That is a route to a finite proof for those bases, not evidence that the gain bound holds in general.
