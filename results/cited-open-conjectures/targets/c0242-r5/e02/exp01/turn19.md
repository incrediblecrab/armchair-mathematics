```python
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb
from sympy import prevprime

# Direct four-coordinate join for the last alternating root. Unlike the
# ternary projections, each subset mask specifies the actual two child bits.
def binomrow(n):
    v = 1
    for k in range(n + 1):
        yield v
        v = v * (n - k) // (k + 1)

@lru_cache(maxsize=8)
def rows(n, p, primitive):
    if primitive:
        d = n - 3
        v = [((-x if k & 1 else x) % p) for k, x in enumerate(binomrow(d))]
        C = [tuple(v[k-i] if 0 <= k-i <= d else 0 for i in range(4))
             for k in range(n + 1)]
    else:
        C = [tuple(((-x if k & 1 else x) % p) * pow(k, j, p) % p
                   for j in range(4)) for k, x in enumerate(binomrow(n))]
    t = n-p
    assert all(not any(C[k]) for k in range(t+1, n-t))
    return C

def baseline(n, kind):
    if kind == "zero":
        return [0]*(n+1)
    if kind == "step":
        return [int(2*k < n) for k in range(n+1)]
    assert kind == "alternating" and n % 2 == 0
    return [1-(k&1) if 2*k<n else ((n-k)&1 if 2*k>n else 0)
            for k in range(n+1)]

def subset_sums(cols, p):
    s0=s1=s2=s3=0
    yield 0,(0,0,0,0)
    for i in range(1,1<<len(cols)):
        low=i&-i
        a,b,c,d=cols[low.bit_length()-1]
        if i&(low<<1):
            a,b,c,d=-a,-b,-c,-d
        s0,s1,s2,s3=(s0+a)%p,(s1+b)%p,(s2+c)%p,(s3+d)%p
        yield i^(i>>1),(s0,s1,s2,s3)

def join(n,p,a,kind,primitive,roots):
    t=n-p
    assert p>n//2 and a<=min(roots)<=max(roots)<=t
    C=rows(n,p,primitive)
    F=baseline(n,kind)
    target=tuple(-sum(v[j] for v,f in zip(C,F) if f)%p for j in range(4))
    ks=[k for j in range(a,t+1) for k in (j,n-j)]
    vs=[tuple((1-2*F[k])*x%p for x in C[k]) for k in ks]
    split=2*((t+1-a)//2)
    bits=p.bit_length()
    def pack(v):
        return (((v[0]<<bits|v[1])<<bits|v[2])<<bits)|v[3]
    R=Counter()
    first_right={}
    right_only=Counter()
    samples={}
    for mask,s in subset_sums(vs[split:],p):
        k=pack(s)
        R[k]+=1
        first_right.setdefault(k,mask)
        if mask and s==target:
            root=a+(split+(mask&-mask).bit_length()-1)//2
            if root in roots:
                right_only[root]+=1
                samples[root]=mask<<split
    counts=Counter(right_only)
    needed=set()
    for mask,s in subset_sums(vs[:split],p):
        if not mask:
            continue
        root=a+((mask&-mask).bit_length()-1)//2
        if root not in roots:
            continue
        k=pack(tuple((v-x)%p for v,x in zip(target,s)))
        needed.add(k)
        if k in R:
            counts[root]+=R[k]
            samples.setdefault(root,mask|(first_right[k]<<split))
    return counts,samples,ks,(len(needed),len(R),len(needed.intersection(R)))

# Independent oracle enumerates complete bit assignments in the block
# and evaluates actual child moments with exact binomial coefficients.
checks=pos=neg=0
for n,p in ((15,11),(18,13),(22,17),(25,19),(30,23)):
    t=n-p
    for kind in (("zero","step") if n&1 else ("zero","step","alternating")):
        a=max(1,t-4)
        F=baseline(n,kind)
        ks=[k for j in range(a,t+1) for k in (j,n-j)]
        cols=[tuple((-1)**(k&1)*comb(n,k)*k**h for h in range(4))
              for k in range(n+1)]
        truth=Counter()
        for flips in product((0,1),repeat=len(ks)):
            if not any(flips):
                continue
            G=F.copy()
            for k,b in zip(ks,flips):
                G[k]^=b
            if all(sum(f*c[h] for f,c in zip(G,cols))%p==0 for h in range(4)):
                truth[a+flips.index(1)//2]+=1
        roots=set(range(a,t+1))
        # Here p does not divide n(n-1)(n-2), so both local row bases
        # are invertibly related modulo p.
        assert n*(n-1)*(n-2)%p
        for primitive in (False,True):
            got,*_=join(n,p,a,kind,primitive,roots)
            assert got==truth,(n,p,kind,primitive,got,truth)
            checks+=1
            pos+=sum(got.values())
            neg+=len(roots)-len(got)
print("direct_binary_join_oracles",checks,"positive_assignments",pos,
      "negative_root_decisions",neg,flush=True)

for n,kind,roots in ((8196,"alternating",{188}),
                     (8194,"zero",{784,785,786}),
                     (8194,"zero",{2556})):
    a=min(roots)
    p=int(prevprime(n-a+1))
    t=n-p
    assert n*(n-1)*(n-2)%p
    previous=None
    for primitive in (False,True):
        counts,samples,ks,sizes=join(n,p,a,kind,primitive,roots)
        if previous is not None:
            assert previous==counts
        previous=counts
        print("n",n,"baseline",kind,"first_deviating_pairs",sorted(roots),
              "prime",p,"block",[a,t],"basis","primitive_differences" if primitive else "raw_child_moments",
              "distinct_required_left_right_intersection",sizes,
              "compatible_bit_assignments_by_root",{r:counts[r] for r in sorted(roots)},flush=True)
        for root,mask in samples.items():
            G=baseline(n,kind)
            for i,k in enumerate(ks):
                G[k]^=(mask>>i)&1
            weights=[k for k,x in enumerate(G) if x]
            mom=tuple(sum((-1)**(k&1)*v*k**j for k,v in enumerate(binomrow(n)) if G[k])
                      for j in range(4))
            if weights and len(weights)<n+1 and not any(mom):
                print("COUNTEREXAMPLE n",n,"weights",weights,"last_bit",G[n],
                      "exact_child_moments",mom,flush=True)
            else:
                print("local_only_sample",root,"nonzero_exact_moment_indices",
                      [j for j,x in enumerate(mom) if x],flush=True)
    if n==8196:
        print("n_8196_remaining_after_last_root",sorted(previous),
              "SIZE_EXHAUSTED" if not previous else "NOT_EXHAUSTED",flush=True)
```
