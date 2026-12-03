[
  {
    "idea": "Reconstruct quintic candidates from one prime-power divisor of a mixed denominator.",
    "why": "This reaches the log’s highest-priority gap: new denominators and defects together beyond q=3000. For d=D u^5 and q≤10^8, a win requires p≤10^12 and u≤135. Thus any divisor L≥800 of q has L^5>2pu, enough for exact continued-fraction reconstruction.",
    "compute": "Take 3000<q≤10^8, k>5000, signed fifth-power-free 1≤|D|≤64, and prime powers L=ℓ^e≤10^8 with L≥800 and ℓ≤97. Lift every root r^5≡D mod L^5, including singular branches. For each convergent j/u of r/L^5, including 0/1, set p=ru−jL^5 and T=p^5−Du^5. Keep positive p,T and find the largest admissible q divisible by L with q^5 dividing T. Reuse the same reconstruction for D=±2, L=3^a, 1≤a≤128, q=Lm, m≤L² coprime to 3 and supported on primes ≤997: here a win implies 4(pu)^8<q^12, again giving 2pu<L^5.",
    "progress_signal": "Recover Reyssat’s 4782969/10609624 as a control, then report distinct new denominators and the best exact ratio. For every search below, skip logged exclusions except controls. Accept a hit only with (s,k,p,q,d), k≥2 not an s-th power, q≥2, gcd(p,kq)=1, M=min(p^s,kq^s), P=|d|pkq, M²−P³>0, and (2pq−1)^s<k(2q²)^s<(2pq+1)^s."
  },
  {
    "idea": "Generate all gap-1 and gap-2 pairs on selected prime supports by Pell equations.",
    "why": "The smallest defects have the best chance of winning. This search allows mixed denominators and every degree s≥4, yet has a proven finite stopping point rather than a height cutoff.",
    "compute": "For S={2,3,5,7,23,r}, prime 11≤r≤503, enumerate distinct squarefree products H>1 of primes in S. Find the fundamental positive Pell unit x₁+y₁√H; skip H if y₁ is not S-smooth, since y₁ divides every yₙ. Enumerate powers through n=max(30,1+max S): beyond 30 a primitive Lucas divisor ℓ of yₙ/y₁ requires n dividing ℓ−1 or ℓ+1. Test xₙ−1,xₙ+1 and their integral halves for coprimality and S-smoothness. In both orders (A,T), extract every A=p^s and the largest q with q^s dividing T.",
    "progress_signal": "The r=109 run must recover Reyssat at x=6436342. Count new admissible presentations, not repeated Pell units from overlapping supports; a completed support gives an all-height result."
  },
  {
    "idea": "Search the even-denominator gap for positive quartic square defects.",
    "why": "The large square-defect exclusion was for odd q. For even q, the coprime halves of p²−h and p²+h permit an exhaustive search with no k or h cutoff.",
    "compute": "For even 100000<q≤10^7, write q=2^e rt over ordered coprime odd splits and put C=2^(4e−2)r^4, D=t^4. Enumerate v/u among convergents of C/D and u/v among convergents of D/C: a win forces 4h²uv<CD, so one orientation suffices for each winning pair. Set h=|Cu−Dv|, k=uv; require h>0, k nonsquare, and Cu+Dv=p² exactly. Test q^5>h^6 p³k. As a cheaper probe beyond this q range, iterate (u,v)→(6u−v,u) from coprime opposite-parity seeds v<u≤64 with 0<|u²−6uv+v²|≤127; extract q from T=16uv(u−v)² with p=u+v.",
    "progress_signal": "For the exhaustive split, report how many candidates pass h^24 k^7<q^8 and how many then have a square midpoint. Keep the Pell-orbit results separate: they sample larger q but do not exclude an interval."
  },
  {
    "idea": "Screen smooth quintic targets by integer roots before solving a Thue–Mahler equation.",
    "why": "This is a low-cost extension of the Reyssat shape. For fixed T, a winning p lies within one of T^(1/5), so two integer-root tests cover every defect in the bounded pass, not just d=2u^5.",
    "compute": "Start with T=3^a ℓ^b, ℓ∈{109,151}, 0≤a,b≤256. Test the floor and ceiling fifth roots, extracting the maximal q with q^5 dividing T. For all-exponent coverage of d=2u^5, solve the primitive equations p^5−2u^5=T with signed u, first on support {3,109}, then {3,151} or {3,7,109}. For each certified solution with u>0, also test the other presentation k=2, q=u, d=T.",
    "progress_signal": "Report the exact maximum for each completed exponent box. Only a certified primitive solution list closes an unbounded support for d=2u^5; the two-root screen alone does not close the swapped orientation."
  },
  {
    "idea": "Sieve near equalities h^m≈Cj^n across degrees without prescribing the defect.",
    "why": "This includes Reyssat but does not fix its degree, radicand or defect. An inhomogeneous exponent sieve can cover a million denominator exponents per prime choice without constructing a million large powers.",
    "compute": "Use distinct primes h,j≤31 and C≤127 prime distinct from both. For n<64 test the h-powers bracketing T=Cj^n. For each dyadic block N≤n<2N up to n<2^20, put r=log(j)/log(h), θ=log(C)/log(h). A win forces |m−nr−θ|<1/N². Use certified intervals to obtain a convergent a/b of r with b>2N. Enumerate integers t with |t−bθ|≤b/N²+2N/b, rounding outward; solve an≡−t mod b in the block and set m=(an+t)/b. For every s≥4 dividing m, test p=h^(m/s), q=j^floor(n/s), k=T/q^s.",
    "progress_signal": "Recover (h,j,C,m,n,s)=(23,3,109,5,10,5). Report blocks certified empty and the best exact gain among survivors, not the smallest logarithmic residual."
  },
  {
    "idea": "Factor signed fifth-power defects across two parts of a quintic denominator.",
    "why": "The coefficient ±1 makes p^5−w^5 factor over the integers. This gives a separate route to denominators containing a large prime, beyond the small-prime reconstruction pilot.",
    "compute": "Take q=rt>3000 with r≤64, prime t≤10^6 congruent to 1 mod 5, and gcd(r,t)=1. Target the split r^5 dividing p−w and t^5 dividing the complementary factor. For each nontrivial fifth root ζ of unity mod t^5, compute B=r^5/(ζ−1) mod t^5. For each convergent j/A of B/t^5 set w=BA−jt^5 and p=w+Ar^5. A win on this split has gcd(A,w)=1 and 2A|w|<t^5. Require positive p, nonzero signed w and integral k=(p^5−w^5)/q^5; test using |d|=|w|^5.",
    "progress_signal": "Count integral reconstructions with large t outside the first search and report their best exact ratio. A negative result covers only the specified factor assignment."
  },
  {
    "idea": "Search positive nonsquare quartic defects d=2y² by a real quadratic norm.",
    "why": "Neither the positive-square split nor the negative-defect norm search covers this sign and square class. One auxiliary continued fraction per multiplier reaches very large q.",
    "compute": "Take β=a+b√2 with 1≤b<a≤256, a−b√2≥1 and nonsquare k=a²−2b²≥2. Let F(t) be the √2 coefficient in β(1−t√2)^4. Isolate its unique root τ in (0,1/√2) and enumerate certified convergents n/m through m≤10^60. Form q=m²−2n² and x+y√2=β(m−n√2)^4. A win forces |y|<q^(1/3), and F′≤−2 forces n/m to be a convergent. For q>10^7 require x=p² exactly and test with the full defect 2y².",
    "progress_signal": "Count directions passing 2^12 y^24 k^7<q^8 and then the exact square test. State the multiplier and m bounds with any exclusion."
  },
  {
    "idea": "Search positive sextic square defects by continued fractions of factor ratios.",
    "why": "For squarefree k, a short list of auxiliary surds covers an odd-denominator range far beyond the unrestricted scan. The final obstruction is an exact cube test.",
    "compute": "For squarefree 2≤k≤10000 and every ordered UV=k, enumerate convergents r/t of (V/U)^(1/6) through t≤10^40. Keep r≥t and odd 10^7<q=rt≤10^80. For a win with d=h², the factors p³±h are Ur^6 and Vt^6 in some order; h<q forces |r/t−(V/U)^(1/6)|<1/(2t²). Require Ur^6+Vt^6=2p³ and h=|Ur^6−Vt^6|/2 a positive integer, then test the gain.",
    "progress_signal": "Report factor pairs exhausted, integral cube midpoints, and the best exact score. Completing the denominator bounds excludes this family without claiming coverage of other sextic defects."
  },
  {
    "idea": "Merge the square-class integral-point searches for degrees divisible by three or four.",
    "why": "Writing T=H y² fixes a square class rather than a single radicand. One certified curve list can test several degrees and every denominator for a fixed (H,d), though obtaining complete lists costs more than a modular sieve.",
    "compute": "For s=3r, r≥2, use Y²=X³−H³d with squarefree 2≤H≤100, 0<|d|≤1000 and H³|d|≤10^7; require X=Hp^r and Y=H²y. For s=4m use Y²=X³−H²dX; require X=Hz², Y=H²zy and enumerate every z=p^m, including m=1. Start the latter with H∈{2,3,5,7,10,13,17,29}, 0<|d|≤31 coprime to H, plus (29,52). In both models take the maximal q with q^s dividing H y² and score T=H y².",
    "progress_signal": "The quartic (H,d)=(5,1) control must recover 3^4−5·2^4=1 and R=32/135. Count a curve as exhausted only with a certified complete integral-point list; individual verified points remain valid candidates."
  },
  {
    "idea": "Use an exact exponent lattice for high-degree radicands supported on two primes.",
    "why": "Two independent exponents escape the logged single-base search. This leaves d unrestricted, but the small-q, high-degree regime is less promising than searches near known high scores.",
    "compute": "For distinct u,v∈{2,3,5,7}, take 2≤q≤32, q<p<min(q³,uvq), gcd(p,uvq)=1, and k=u^i v^j with 1≤i,j<s. Cover 12≤s≤4095 in bins H≤s<2H. Put B=q^floor(H/3) and use certified intervals to round B log(p/q), B log u, B log v to L,U,V. Enumerate integer vectors (s,i,j,sL−iU−jV) in the exponent box with last coordinate of absolute value ≤3H+1. This retains every win because its unscaled logarithmic residual is below q^(−s/3). Score survivors with integer powers.",
    "progress_signal": "Report degree bins excluded by exact lattice enumeration and the exact gain for any survivor. A short vector alone is not evidence against the bound."
  }
]
