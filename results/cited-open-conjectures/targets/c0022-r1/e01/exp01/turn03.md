```python
from math import comb, gcd, lcm
from collections import Counter
from sympy import primerange, n_order

# Follow the k=23 lead to every prime k<=1023 with ord_k(2)=(k-1)/2.
# A word of length k is a subset of H, and is in the relation code iff
# its field sum is zero. The double uses precisely the even relation words.
def rem(a,b):
    while a and a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a

def pgcd(a,b):
    while b:
        a,b = b,rem(a,b)
    return a

def longest_cyclic_run(S,k):
    assert len(S)<k
    best = run = 0
    for i in range(2*k):
        run = run+1 if i%k in S else 0
        best = max(best,run)
    return best

def possible(k, double):
    m = (k-1)//2
    roots = {pow(2,j,k) for j in range(m)}
    other = set(range(1,k))-roots
    assert len(roots)==len(other)==m
    # The quadratic-residue indicator polynomial is idempotent mod X^k+1.
    # Its gcd with Phi_k is one irreducible factor of degree m.
    f = pgcd(sum(1<<j for j in roots),(1<<k)-1)
    assert f.bit_length()==m+1 and rem((1<<k)+1,f)==0
    g = f^(f<<1) if double else f
    redundancy = g.bit_length()-1
    # Consecutive check roots, allowing either choice of primitive root.
    extra = {0} if double else set()
    lb = 1+max(longest_cyclic_run(S|extra,k) for S in (roots,other))
    # Every multiple of g of degree < k is an explicit relation word.
    ub = g.bit_count()
    for a in range(1,min(11,k-redundancy)):
        for mask in range(1<<a,(1<<(a+1)),2):
            v = g
            for j in range(1,a+1):
                if mask>>j & 1:
                    v ^= g<<j
            ub = min(ub,v.bit_count())
    even_g = f^(f<<1)
    # Check divisibility by four on a basis and binary orthogonality of
    # every two basis rows; all shifts here are ordinary polynomial shifts.
    de = (even_g.bit_count()%4==0 and
          all((even_g & (even_g<<j)).bit_count()%2==0
              for j in range(1,k-even_g.bit_length()+1)))
    # All-ones is an odd relation, so odd weights complement even weights.
    assert rem((1<<k)-1,f)==0
    eligible = []
    for s in range(max(lb,3),ub+1):
        if double and s%2: continue
        if de and (s if s%2==0 else k-s)%4: continue
        if sum(comb(k,j) for j in range((s-1)//2+1)) > 1<<redundancy:
            continue
        t = s//2
        # If s is the minimum relation weight, all t-subsets are leaders.
        # For even s, c_t=t*(1+lambda_T); for odd s, a_t=(t+1)*lambda_T.
        # Thus distance-regularity forces minimum supports to be a t-design.
        # Distinct minimum supports intersect in at most t points.
        cap = (k-t)//(s-t)
        step = 1
        for j in range(t-1,-1,-1):
            den = comb(s-j,t-j)
            step = lcm(step,den//gcd(den,comb(k-j,t-j)))
            if step>cap: break
        if step<=cap:
            eligible.append((s,step,cap))
    return lb,ub,eligible

stats = Counter()
for k0 in primerange(7,1024):
    k = int(k0)
    if n_order(2,k)!=(k-1)//2: continue
    results = [possible(k,P) for P in (True,False)]
    if k==23:
        assert 8 in [r[0] for r in results[0][2]]
        assert 7 in [r[0] for r in results[1][2]]
    for mode,(_,_,eligible) in zip(("double","base"),results):
        stats[mode, "unresolved" if eligible else "non_DR"] += 1
    print("k",k,"double then base (BCH lower, explicit upper, admissible minimum weights):",
          [(lb,ub,[s for s,_,_ in L]) for lb,ub,L in results])
print("index-two prime screen",dict(stats))
```
