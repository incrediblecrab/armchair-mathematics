```python
from math import comb
from collections import Counter
import sys
sys.setrecursionlimit(10000)

n, p = 8266, 4133
K = list(range(1669, 3299))  # All other reflection pairs were forced zero.
N = len(K)
B = [1]
for k in range(1, K[-1]+1):
    B.append(-B[-1]*(n-k+1)//k)
assert B[K[0]] == (-1)**K[0]*comb(n,K[0])
assert B[K[-1]] == comb(n,K[-1])

def exhaust(pal):
    # pal: variable = F(k) = F(n-k); otherwise variable = D_k.
    w = [B[k]*(1 if pal else p-k) for k in K]
    v = [z*(p-k)**2 for k,z in zip(K,w)]
    def prefix(seq):
        out = [0]
        for z in seq:
            out.append(out[-1]+z)
        return out
    W,V = prefix(map(abs,w)),prefix(map(abs,v))
    sw,sv = prefix(w),prefix(v)
    tests = [[]]
    for m in range(1,N+1):
        k = K[m-1]
        row = []
        for a in range(10):
            c = (p-k+a)**2
            j = max(0,m-a)
            # Exact sum over i<m of |v[i]-c*w[i]|, split at its sign change
            # after factoring out the alternating sign of w[i].
            bound = 2*(V[j]-c*W[j])-(V[m]-c*W[m])
            assert bound >= 0
            row.append((c,bound))
        tests.append(row)

    vals = (0,1) if pal else (0,1,-1)
    g = [k if pal else 1 for k in K]
    h = [pow(k,-1,p) if pal else k*k%p for k in K]
    def residue(a):
        return a%p if pal else a
    # For the last nine free pairs, tabulate exact attainable congruences.
    reach = [{(0,0)}]
    for i in range(9):
        reach.append({(residue(a+d*g[i]),(b+d*h[i])%p)
                      for a,b in reach[-1] for d in vals})

    stats = Counter()
    viable_roots = []
    survivors = []
    path = []
    def visit(m,u,z,a,b,root=False):
        stats["nodes"] += 1
        if not pal and abs(a)>m:
            stats["count bound"] += 1
            return
        if m<len(reach) and (residue(-a),(-b)%p) not in reach[m]:
            stats["divided constraints"] += 1
            return
        # The unassigned sum must equal -(u,z). In the binary case,
        # convert each remaining bit e into a sign 2e-1 for the bounds.
        U,Z = (2*u+sw[m],2*z+sv[m]) if pal else (u,z)
        if abs(U)>W[m] or abs(Z)>V[m]:
            stats["single moment bound"] += 1
            return
        for c,bound in tests[m]:
            if abs(Z-c*U)>bound:
                stats["combined moment bound"] += 1
                return
        if root:
            viable_roots.append(path[0][0])
        if m==0:
            assert u==z==0 and residue(a)==b%p==0
            stats["exact branch survivors"] += 1
            if len(survivors)<5:
                survivors.append(tuple(path))
            if pal:
                supp = sorted(i for k,d in path for i in (k,n-k))
                moments = tuple(sum(B[min(i,n-i)]*i**j for i in supp)
                                for j in range(4))
                assert moments==(0,0,0,0)
                print("EXACT COUNTEREXAMPLE:",n,supp,moments,flush=True)
            return
        i = m-1
        for d in vals:
            if d:
                path.append((K[i],d))
            visit(i,u+d*w[i],z+d*v[i],residue(a+d*g[i]),(b+d*h[i])%p)
            if d:
                path.pop()

    # Each nonzero vector has one largest occupied index. Reflection lets
    # us set its D to +1 in the asymmetric branch without loss.
    for i,k in enumerate(K):
        path.append((k,1))
        visit(i,w[i],v[i],g[i],h[i],True)
        path.pop()
    print("branch:", "D=0, nonempty" if pal else "D!=0, up to reflection")
    print("largest indices tested:",N,"range",(K[0],K[-1]))
    print("largest indices surviving initial bounds:",viable_roots)
    print("node counts:",dict(stats))
    print("exact branch survivors:",stats["exact branch survivors"],
          "first five:",survivors,flush=True)
    return stats["exact branch survivors"]

asymmetric = exhaust(False)
symmetric = exhaust(True)
if asymmetric==symmetric==0:
    print("Both branches exhausted. The only normalized profile is zero; Delta(8266)<=3.")
elif asymmetric:
    print("Asymmetric vectors still require Boolean lifting and all four exact moments.")
```
