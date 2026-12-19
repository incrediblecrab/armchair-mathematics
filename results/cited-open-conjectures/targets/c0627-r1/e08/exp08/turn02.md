REPORT:

**The entire proposed family is ruled out.** Every length-294 sequence in it has a 150-term zero sum using exactly \((20,20,10,0)\) selector-one copies of \((0,u,v,w)\). Neither \(w\) nor the four height-one origin copies are needed.

The 50 marked terms sum to \(5s\) in the first five coordinates, where \(s=4u+2v\bmod 5\). For each of the \(5^5=3{,}125\) values of \(s\), I enumerated all axis totals \(n_i\in[0,48]\) with \(n_i\equiv-5s_i\pmod{25}\), retaining those with \(n_0=100-\sum_i n_i\in[0,24]\). For each margin, I counted indexed choices by weighting each axis upper count \(a_i\) by \(\binom{24}{a_i}\binom{24}{n_i-a_i}\) and requiring \(\sum_i a_i\equiv-s_5\pmod5\). Every \(s\) admitted a completion: 10 had one feasible margin, 1,210 had four, and 1,905 had six.

Independence implies \(s\ne0\). Over nonzero \(s\), the minimum indexed count **from this fixed mark profile alone** was exactly `437805402432897406207254169401646450811841344849841609216000`, attained at \(s=(2,2,2,4,2)\). This is a lower bound on \(N_{150}\), not its full value.

For a concrete certificate, take \(u=e_1,v=e_2,w=e_3\). Alongside the 50 marks, select five lower origin copies, axis lower counts \((5,24,24,22)\), and axis upper counts \((0,16,1,3)\). These are 150 terms with integer coordinate sums \((25,50,25,25,100,50)\), all divisible by 25. Thus the selector construction gives no counterexample; the general conjecture is not decided by this test.
