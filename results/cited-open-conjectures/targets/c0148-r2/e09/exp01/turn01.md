```python
from itertools import product, combinations_with_replacement
from collections import defaultdict
from functools import lru_cache
from math import comb
from time import monotonic

# Sparse Laurent polynomials in q, with exact integer coefficients.
def clean(p):
    return {i: c for i, c in p.items() if c}

def addmul(out, a, b):
    for i, x in a.items():
        for j, y in b.items():
            out[i+j] += x*y

def exactdiv(a, b):
    a, b = defaultdict(int, clean(a)), clean(b)
    assert b
    if not a:
        return {}
    lo, hi = min(a)-min(b), max(a)-max(b)
    k = max(b)
    out = {}
    for j in range(hi, lo-1, -1):
        v, rem = divmod(a[j+k], b[k])
        assert rem == 0, (j, rem)
        if v:
            out[j] = v
            for i, c in b.items():
                a[i+j] -= c*v
    assert not clean(a), ("nonzero polynomial remainder", clean(a), b)
    return out

@lru_cache(None)
def weight(d, l, s):
    # q^d (1-q^-2)^l (1-q^2)^s
    w = defaultdict(int)
    for a in range(l+1):
        for b in range(s+1):
            w[d-2*a+2*b] += (-1)**(a+b)*comb(l,a)*comb(s,b)
    return clean(w)

def weyl(r):
    N = r+1
    rho = tuple(range(r, -1, -1))
    cap = (1,) + (2,)*(r-2) + (1,)
    masks = {}
    for p in product(*(range(v+1) for v in cap)):
        z = (0,)+p+(0,)
        nu = tuple(rho[i]+z[i]-z[i+1] for i in range(N))
        if all(nu[i] >= nu[i+1] for i in range(r)) and nu[-1] >= 0:
            masks[p] = nu
    order = sorted(masks, key=sum)
    F = {}
    nonidentity = 0

    for p in order:
        nu = masks[p]
        if not any(p):
            F[p] = {0: 1}
            continue
        beta = tuple(nu[i]+rho[i] for i in range(N))
        # Group identical weights before doing polynomial arithmetic.
        groups = defaultdict(int)
        for i in range(N):
            # Undo transfers j -> i on the left and i -> j on the right.
            # The load on every crossed cut must be at most p[cut].
            def side(left):
                js = range(i-1,-1,-1) if left else range(i+1,N)
                choices = [()]
                reachable = []
                for j in js:
                    cut = j if left else j-1
                    if p[cut] == 0:
                        break
                    reachable.append(j)
                    choices.append((j,))
                if reachable and p[i-1 if left else i] == 2:
                    for near, far in combinations_with_replacement(reachable, 2):
                        shared = p[near:i] if left else p[i:near]
                        if min(shared) == 2:
                            choices.append((near,far))
                return choices

            L, R = side(True), side(False)
            for ll in L:
                for rr in R:
                    if not (ll or rr):
                        continue
                    a = list(beta)
                    for j in ll:
                        a[j] += 1
                    for j in rr:
                        a[j] -= 1
                    a[i] += len(rr)-len(ll)
                    if min(a)<0 or len(set(a))!=N:
                        continue
                    alpha = sorted(a, reverse=True)
                    v = 0
                    b = []
                    for j in range(r):
                        v += 2*rho[j]-alpha[j]
                        b.append(v)
                    b = tuple(b)
                    if b not in masks:
                        continue
                    assert b in F and all(x<=y for x,y in zip(b,p))
                    sign = 1
                    if a != alpha:
                        nonidentity += 1
                        sign = (-1)**sum(x<y for j,x in enumerate(a) for y in a[j+1:])
                    groups[b, nu[i]-rho[i], len(set(ll)), len(set(rr))] += sign

        rhs = defaultdict(int)
        for (b,d,l,s), mult in groups.items():
            if mult:
                w = {j: mult*c for j,c in weight(d,l,s).items()}
                addmul(rhs, w, F[b])
        den = defaultdict(int, {0:N})
        for i in range(N):
            den[nu[i]-rho[i]] -= 1
        F[p] = exactdiv(rhs, den)
    return rho, cap, masks, order, F, nonidentity

# Independent plethystic skew-Schur evaluation by a horizontal strip
# followed (from outside to inside) by a vertical strip.
@lru_cache(None)
def skew(outer, positive_q):
    out = defaultdict(lambda: defaultdict(int))
    N = len(outer)
    for tau in product(*(range(lo,hi+1) for lo,hi in zip(outer[1:]+(0,),outer))):
        H = sum(outer)-sum(tau)
        for v in product(*(range(1+int(x>0)) for x in tau)):
            k = tuple(x-y for x,y in zip(tau,v))
            if any(k[j]<k[j+1] for j in range(N-1)):
                continue
            V = sum(v)
            out[k][H if positive_q else V] += (-1)**V
    return {k: clean(w) for k,w in out.items() if clean(w)}

def skewcheck(rho, masks, order, F):
    G = {}
    N = len(rho)
    for p in order:
        nu = masks[p]
        if not any(p):
            G[p] = {0:1}
            continue
        rhs = defaultdict(int)
        target = skew(nu, False)
        for b, gb in G.items():
            if not all(x<=y for x,y in zip(b,p)):
                continue
            source = skew(masks[b], True)
            K = defaultdict(int)
            for k in target.keys() & source.keys():
                addmul(K, target[k], source[k])
            addmul(rhs, clean(K), gb)
        # epsilon_rho - epsilon_nu
        den = defaultdict(int)
        for i in range(N):
            for d,c in ((rho[i]+i,1),(nu[i]+i,-1)):
                den[d] += c
                den[d+1] -= c
        G[p] = exactdiv(rhs, den)
        assert G[p] == F[p], (p,G[p],F[p])
    print("r=4 skew-Schur polynomial matches:",len(G),flush=True)

for r in range(4,10):
    start = monotonic()
    rho,cap,masks,order,F,nonid = weyl(r)
    if r == 4:
        skewcheck(rho,masks,order,F)
    A = comb(r+1,3)
    counts = [0,0,0]  # negative, zero, positive on 0 <= d <= A
    gaps = 0
    for p,pol in F.items():
        assert all(pol.get(-j,0)==c and abs(j)<=A for j,c in pol.items())
        if pol:
            gaps += len(pol) != max(pol)-min(pol)+1
        for d in range(A+1):
            c = pol.get(d-A,0)
            counts[1+(c>0)-(c<0)] += 1
            if c<0:
                print("NEGATIVE",r,rho,masks[p],d,c,flush=True)
    bottom = F[cap]
    print("r",r,"targets",len(F),"nonidentity signed paths",nonid,
          "half counts (-,0,+)",counts,"gapped targets",gaps,
          "bottom",masks[cap],"support endpoints",(A+min(bottom),A+max(bottom)),
          "edge",bottom[min(bottom)],"mid",bottom.get(0,0),
          "seconds",round(monotonic()-start,2),flush=True)
    if r==4:
        print("r=4 bottom, first edge through midpoint:",
              [bottom.get(j,0) for j in range(min(bottom),1)],flush=True)
``
