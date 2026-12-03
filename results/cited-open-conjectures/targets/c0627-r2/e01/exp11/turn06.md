REPORT:

**No counterexample.** Every rank-four split-atom cycle with arbitrary invertible local bases has a \(4q\)-term zero sum for every \(q=3^n\ge9\). The binary private-coordinate cycle also has an explicit \(2mq\)-term zero sum for every word, not just the eight words tested.

**Split atoms.** At \(q=9\), all \(3{,}888^4=228{,}509{,}902{,}503{,}936\) ordered four-frame cycles admitted degree \(36\), even with the multiplicity caps reduced from \((8,4,5)\) to \((8,4,4)\). The exact test recorded each local choice \((x,y,h)\) as a transfer \(a\to b\) when its coordinate sum was \((-a,b)\), at degree \(x+y+h\). It matched two-site paths at both boundaries with complementary degrees totaling \(36\). Of the normalized variants, \(1{,}057{,}907{,}755{,}980\) first closed at starting residue \(0\), another \(8{,}459{,}262\) at residue \(1\), and the last \(54\) at residue \(2\). Thus fixing the starting residue at zero would have reported false candidates. For the specified constant frame, the full length-\(68\) sequence had exactly \(N_{36}=5{,}119{,}834{,}494{,}789{,}154\) indexed zero sums.

The reduced caps make this exhaustive result lift: for \(q=9t\), reduce the four bases modulo \(9\) and multiply every selected multiplicity in a degree-\(36\) witness by \(t\). The resulting length is \(36t=4q\), every coordinate sum is divisible by \(9t\), and \((8t,4t,4t)\) fits the prescribed caps.

**Private coordinates.** At \(m=3,q=27\), all eight words had \(N_{162}>0\) at length \(318\). A single witness explains every word: at site \(i\), take all \(q-1\) copies of \(c_i e_i\) and no private carriers. Set \(h_i=c_{i+1}-1\) cyclically; from the second factor take \(q-1-h_i\) copies of \(e_i\), two of \(e_{i+1}\), and \(h_i\) of \(e_i+e_{i+1}\). This takes exactly \(2q\) terms per site. Every private sum is zero, and shared coordinate \(i\) receives exactly
\[
c_i(q-1)+(q-1)+2+h_{i-1}=(c_i+1)q.
\]
Thus the private construction is ruled out for all binary words and cycle lengths in the proposed range. The split construction is ruled out in rank four; higher split ranks and the general conjecture remain undecided.
