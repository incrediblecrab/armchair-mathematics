> They conjectured, and verified for \(n \le 37\), that consecutive necklaces in this order differ in a single bit except immediately after powers of odd primes (in their sense).

> The hypothesis there, adjacency in \(Q_n\) of consecutive necklaces of \(D_n\), is Conjecture 1 below. It is implied by the conjecture as stated in [1], which asks that consecutive first-occurrence words, constants included, differ in one bit.

- “Words are \(x=x_1x_2\cdots x_n\), and \(\rho(x)=x_2\cdots x_nx_1\) is the left rotation; \(\langle x\rangle\) denotes the necklace (rotation class) of \(x\), and \(e_i\) the word with a single 1 in position \(i\).”
- “Degni and Drisko [1] order necklaces by the first occurrence of a representative in the binary reflected Gray code (BRGC).”
- “The BRGC lists \(g(t)=t\oplus\lfloor t/2\rfloor\), \(t=0,\ldots,2^n-1\), as \(n\)-bit words with the most significant bit first. Its inverse is the prefix-parity map: \(\operatorname{rk}(x)=g^{-1}(x)\) has binary digits \(\pi(x)_i=x_1\oplus\cdots\oplus x_i\).”
- “The first occurrence of a necklace is its rotation of smallest rank. Let \(D_n\) be the list of the nonconstant necklaces of length \(n\) ordered by the ranks of their first occurrences. (Degni and Drisko list all necklaces; \(0^n\) has rank 0 and \(1^n\) is the only necklace whose first occurrence begins with 1, so \(D_n\) is a contiguous part of their list.)”
- “the necklace graph \(Q_n\), whose vertices are the nonconstant necklaces of length \(n\) and whose edges join necklaces having representatives at Hamming distance one.”
