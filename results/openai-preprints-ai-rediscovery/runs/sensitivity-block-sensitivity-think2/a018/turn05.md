REPORT: Neither `answer_P` nor `answer_notP` was proved. Lean compiled `PortScale.notP_of_accepting_law` without `sorry`; no separate axiom audit was run.

The theorem reduces a refutation to one finite Boolean table \(g\) with \(g(0)=0\) and one probability law on its accepting words \(Y\). It suffices that at **every** input \(x\),
\[
\sum_{i:\,g(x^{\{i\}})\ne g(x)}\sqrt{\Pr(Y_i=1)}<1.
\]
No further gates are needed. The proof rounds a strict witness to integer coordinate prices with sensitivity budget \(L\) and \(m>L^2\) accepting word occurrences. Taking the \(k\)-fold tensor power *before* replacing coordinates by Boolean routing tables gives block sensitivity at least \(m^k\) and sensitivity at most \(3L^k\). The factor \(3\) is paid only once.

**The missing object is a table and law satisfying the strict inequality.** A concrete next search is to fix unequal integer prices \(p_i\) and \(L^2+1\) word occurrences, with coordinate \(i\) used at most \(p_i^2\) times. Pin those words true and zero false. For each input \(x\) and each inclusion-minimal \(T\) with \(\sum_{i\in T}p_i>L\), require at least one \(i\in T\) with \(g(x)=g(x^{\{i\}})\). These constraints encode the full sensitivity budget exactly; a satisfying table would instantiate the compiled `PortScale.notP_of_gate`.
