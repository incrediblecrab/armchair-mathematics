“They observed that a theorem of Brenti gives the real-rootedness for each \(A_{k,S}(x)\) and conjectured the same property for \(A_{k,i}\) [6, Conjecture 15].”

- “\(x^n=\displaystyle\sum_{k=0}^{n}\mathrm{JS}(n,k;z)\prod_{i=0}^{k-1}\bigl(x-i(i+z)\bigr)\), with the empty product equal to 1, see [9, p. 21, (3.4)] for instance.”
- “Let \(f_k(n;z)=\mathrm{JS}(n+k,n;z)\). For \(0\le i\le k\), let \(p_{k,i}(n)\) be the coefficient of \(z^i\) in \(f_k(n;z)\). Following Gessel, Lin and Zeng [6, Theorem 1], the Jacobi-Stirling descent polynomial \(A_{k,i}(x)\) can be defined by
  \[
  \sum_{n\ge0}p_{k,i}(n)x^n=\frac{xA_{k,i}(x)}{(1-x)^{3k-i+1}},
  \]
  where \(k\ge1\). Here we remove the common factor \(x\) from the numerators used in [6], see Table 1.”
- “Define the multiset \(M_k=\{\bar1,1,1,\bar2,2,2,\ldots,\bar k,k,k\}\), where the elements are ordered by
  \[
  \bar1<1<\bar2<2<\cdots<\bar k<k.
  \]
  Let \([\bar k]=\{\bar1,\bar2,\ldots,\bar k\}\). For any subset \(S\subseteq[\bar k]\), set \(M_{k,S}=M_k\setminus S\).”
- “A permutation of \(M_{k,S}\) is a Jacobi-Stirling permutation if for each \(i\), \(1\le i\le k\), all entries between the two occurrences of the unbarred \(i\) are larger than \(i\). Let \(\mathrm{JSP}_{k,S}\) be the set of Jacobi-Stirling permutations of \(M_{k,S}\), and let
  \[
  \mathrm{JSP}_{k,i}=\bigcup_{\substack{S\subseteq[\bar k]\\|S|=i}}\mathrm{JSP}_{k,S},
  \]
  where the union is taken over all choices of \(i\) deleted barred letters.”
- “Let \(w=w_1w_2\cdots w_m\) be a word on a totally ordered alphabet. We say that \(w_i\) is a descent of \(w\) if \(w_i>w_{i+1}\), where \(i\in[m-1]\). Let \(\mathrm{des}(w)\) be the number of descents of \(w\). Let
  \[
  A_{k,S}(x)=\sum_{w\in\mathrm{JSP}_{k,S}}x^{\mathrm{des}(w)}.
  \]”
- “Gessel, Lin and Zeng [6, Theorem 2] proved that \(A_{k,i}(x)\) enumerates \(\mathrm{JSP}_{k,i}\) by descents. Hence
  \[
  A_{k,i}(x)=\sum_{\substack{S\subseteq[\bar k]\\|S|=i}}A_{k,S}(x).
  \]”
- “Let \(\mathrm{RZ}\) denote the set of nonzero real polynomials with only real zeros.”
