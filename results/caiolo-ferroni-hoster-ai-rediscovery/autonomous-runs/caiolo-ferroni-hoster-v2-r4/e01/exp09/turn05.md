```python
from functools import cache
from math import comb, factorial
from time import monotonic

@cache
def stir(n,k,first=False):
    if k < 0 or k > n:
        return 0
    if n == 0:
        return 1
    return stir(n-1,k-1,first) + (n-1 if first else k)*stir(n-1,k,first)

# Independent computation from Thm 4.1, weighting each merged block by
# its absolute Mobius number instead of inverting the unweighted flat counts.
# Proper color classes have EGF e^u+e^v-1+w, since each old mixed block
# is universal. The linear chromatic coefficient gives the Mobius number.
# After sign twist, the EGF for one new mixed block is therefore
# M = -log(e^-u + e^-v - 1 - w) - u - v
#   = -u - log(1 - e^v*(1-e^-u+w)).
@cache
def weights(P,c,k):
    out = []
    for s in range(c,P+c+1):
        v = sum(comb(P,h)*stir(P-h,s-c)*stir(s,k-h,True)
                for h in range(min(P,k)+1))
        if v:
            out.append((s, (-1)**(P+s-c)*v))
    return out

@cache
def mixed(P,Q,c):
    # P!Q!c! [u^P v^Q w^c] M^k/k!, expanded via unsigned Stirling
    # numbers of the first kind for the power of the logarithm.
    if P > Q:
        return mixed(Q,P,c)
    powers = [s**Q for s in range(P+c+1)]
    out = []
    for k in range(c+P+1):
        v = sum(z*powers[s] for s,z in weights(P,c,k))
        assert v >= 0
        if v:
            out.append((k,v))
    return out

def make_solver(A,N):
    # Every quotient has a vertex cover of size at most A. Thus at s
    # vertices it admits at most A*s covers in the flat lattice. Thm 4.9
    # bounds H(1) by 2^(N-2) times the number of maximal chains.
    bits = ((2*A)**N*factorial(N)).bit_length()
    mask = (1 << bits)-1
    choose = [[comb(i,j) for j in range(i+1)] for i in range(N+1)]

    @cache
    def tail(p,q,c):
        if p > q:
            return tail(q,p,c)
        if p+q+c == 1:
            return 1
        return evaluate(p,q,c,False)

    def evaluate(p,q,c,first):
        # In a tail, the first strict hop has weight |mu|*(x+...+x^(d-1)).
        # In H it has weight |mu|*(1+...+x^(d-1)): the extra constant
        # accounts for the unrestricted initial Mobius factor in Thm 4.1.
        n = p+q+c
        gaps = [0]*n
        for i,bi in enumerate(choose[p]):
            for j,bj in enumerate(choose[q]):
                t = n-i-j
                scale = bi*bj
                for k,v in mixed(p-i,q-j,c):
                    d = t-k
                    if d >= (1 if first else 2):
                        gaps[d] += (scale*v)*tail(i,j,k)
        num = sum(v << (d*bits) for d,v in enumerate(gaps) if v)
        num -= sum(gaps) << (0 if first else bits)
        ans,rem = divmod(num,mask)
        assert not rem and ans >= 0
        return ans

    def polynomial(a,b):
        assert a <= A and a+b <= N
        v = evaluate(a,b,0,True)
        h = []
        while v:
            h.append(v & mask)
            v >>= bits
        assert h == h[::-1] and min(h) > 0 and len(h) == a+b-1
        assert h[0] == sum((-1)**(a-j)*stir(a,j)*factorial(j-1)*j**b
                           for j in range(1,a+1))
        return h
    return polynomial, tail.cache_clear

def sign(f,k,j):
    z = f[-1]
    for v in reversed(f[:-1]):
        z = v - ((k*z) >> j)
    # Exact sign: |k/2^j| <= 1, so total rounding error < len(f).
    if abs(z) <= len(f):
        z,e = f[-1],0
        for v in reversed(f[:-1]):
            e += j
            z = (v << e)-k*z
    return (z>0)-(z<0)

def certify(h):
    d = len(h)-1
    f = h
    if d%2:
        f = [h[0]]
        for v in h[1:-1]:
            f.append(v-f[-1])
        assert f[-1] == h[-1]
    J = max(1,max(v.bit_length()-u.bit_length()+2 for u,v in zip(h,h[1:])))
    for density in (1,4,16):
        prev = sign(f,1,0)
        changes = 0
        for j in range(J+2):
            e = (max(1,d*density//(1+j)**2)-1).bit_length()
            for k in range((2<<e)-1,(1<<e)-1,-1):
                s = sign(f,k,j+1+e)
                if s:
                    changes += bool(prev and prev != s)
                    prev = s
        changes += prev == -1
        if changes == d//2:
            return d,d,0
    import sympy as sp
    x = sp.Symbol("x")
    F = sp.Poly.from_list(h[::-1],x,domain=sp.QQ).sqf_part()
    seq = F.sturm()
    plus = [1 if p.LC()>0 else -1 for p in seq]
    minus = [s*(-1)**p.degree() for s,p in zip(plus,seq)]
    V = lambda s: sum(u!=v for u,v in zip(s,s[1:]))
    return F.degree(),V(minus),V(plus)

def previously_certified(a,b):
    if a <= 6:
        return b <= {3:180,4:94,5:90,6:84}[a]
    return a+b <= 70 or (a+b == 71 and a <= 34)

def run():
    start = monotonic()
    count = new = 0
    for A,N,rows in [(3,303,[(3,300)]),
                     (10,138,[(a,128) for a in range(4,11)])]:
        H,clear = make_solver(A,N)
        for a,end in rows:
            for b in range(a,end+1):
                h = H(a,b)
                if (a,b) == (3,3):
                    assert h == [31,481,1075,481,31]
                if (a,b) == (6,6):
                    assert h[:6] == [1441923,569394843,20811370421,
                                     202250066579,726017637477,1098090327323]
                ds,vm,vp = certify(h)
                if vm-vp < ds:
                    print("WITNESS", (a,b), "H ascending",h,
                          "sqfree degree,V-,V+",(ds,vm,vp),flush=True)
                    return
                assert (ds,vm,vp) == (a+b-2,a+b-2,0)
                count += 1
                new += not previously_certified(a,b)
                if b%50 == 0 or b == end:
                    print("row",a,"through",b,"degree,V-,V+",(ds,vm,vp),
                          "new distinct graphs",new,"seconds",round(monotonic()-start,1),
                          flush=True)
                if monotonic()-start > 240:
                    print("time stop: last", (a,b),"this run",count,
                          "new",new,"union",1303+new,flush=True)
                    return
        clear()
    print("complete: this run",count,"new",new,"union",1303+new,flush=True)

run()
```
