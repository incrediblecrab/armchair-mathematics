```python
from functools import cache
from math import comb
from time import monotonic

# Basis at size p: x^(p+1-2k) S^(k-h) (yz)^h, S=y²+z².
# All dictionaries below use exact Python integers.
def mul(A,B):
    C = {}
    for (a,h),v in A.items():
        for (b,i),w in B.items():
            key = a+b,h+i
            C[key] = C.get(key,0)+v*w
    return C

U = {(0,0):1,(2,0):1,(1,1):4}
V = {(0,1):1,(2,1):1,(1,0):1}

@cache
def num(k,h):
    if k == 0:
        return {(0,0):1}
    return mul(num(k-1,h-1),V) if h else mul(num(k-1,0),U)

def extract(A,D,q):
    out = {}
    for (b,h),v in A.items():
        if b <= q and (q-b)%2 == 0:
            t = (q-b)//2
            c = comb(D+t-1,t) if D else int(t==0)
            out[h] = out.get(h,0)+v*c
    return out

@cache
def ker(k,h,j,q):
    f = num(k,h)
    d = {}
    for (b,i),c in f.items():
        d[b,i] = d.get((b,i),0)+b*c
        d[b+2,i] = d.get((b+2,i),0)+(4*k-b)*c
    A = extract(mul(f,num(j,j)),2*(k+j),q)
    B = extract(mul(d,num(j,j)),2*(k+j)+1,q)
    return tuple((i,A.get(i,0),B.get(i,0)) for i in A.keys()|B.keys())

@cache
def col(K,p,r,k,h):
    e = p+1-2*k
    assert e>=0
    out = []
    for j in range(min(r,K-k)+1):
        q = r-j
        if j and e+q<j:
            continue
        for i,A,B in ker(k,h,j,q):
            if j:
                z = comb(e+q-1,j-1)*(e*A+B)
                v,rem = divmod(z,j)
                assert rem==0
            else:
                v = A
            if v:
                assert i%2 == (p+r)%2
                out.append((k+j,i,v))
    return tuple(out)

def actual(profile):
    p,F = 0,{(0,0):1}
    s = sum(profile)%2
    K = 4+s
    for r in profile:
        H = {}
        for (k,h),v in F.items():
            for n,i,w in col(K,p,r,k,h):
                H[n,i] = H.get((n,i),0)+v*w
        p,F = p+r,H
    a,b,c = (F.get((K,s+2*i),0) for i in range(3))
    return (a,b,c),4*b-16*a-c,b*b-4*a*c,(a,4*a+b,6*a+2*b+c,4*a+b,a)

assert actual((5,3))[0] == (1,174,286)
assert actual((1,8))[:2] == ((1,26,23),65)

def diff(seq):
    D = []
    while seq:
        D.append(seq[0])
        seq = [y-x for x,y in zip(seq,seq[1:])]
    return D

def experiment(s):
    K = 4+s
    # Only cache previously unresolved suffixes, not every candidate child.
    @cache
    def W(suf,p,k,h):
        if not suf:
            return (-16,4,-1)[(h-s)//2] if k==K else 0
        return apply(suf[1:],p,suf[0],k,h)

    def apply(suf,p,r,k,h):
        return sum(v*W(suf,p+r,n,i) for n,i,v in col(K,p,r,k,h))

    def base(p_parity,k,minp):
        p = max(1,2*k-1,minp)
        return p+(p_parity-p)%2

    checked_empty = 0
    smallest_empty = None
    def small(suf,r):
        nonlocal checked_empty,smallest_empty
        total = r+sum(suf)
        u = (s-total)%2
        if u==0 and total>=8+s:
            ell = apply(suf,0,r,0,0)
            checked_empty += 1
            witness = (ell,(r,)+suf)
            if smallest_empty is None or witness<smallest_empty:
                smallest_empty = witness
            if ell<0:
                print("ACTUAL L<0:",(r,)+suf,total//2-4,actual((r,)+suf),flush=True)
        for k in range(1,K+1):
            p0 = base(u,k,8+s-total)
            for h in range(u,k+1,2):
                D = diff([apply(suf,p0+2*a,r,k,h) for a in range(K-k+2)])
                assert D[-1]==0,(s,suf,r,k,h,D)
                if min(D)<0:
                    return False
        return True

    # For r>=K+1, q=r-j>=1. On a parity grid [a^q]N(a)/(1-a²)^D
    # has degree at most D-1: the binomial polynomial also gives zero
    # at missing initial terms since deg N <= 2D-2 for the kernels here
    # (the k=j=0 constant kernel has zero tail).
    # In a k -> k+j transition, A has r-degree <=2(k+j)-1 and B <=2(k+j).
    # After the fixed suffix the weight has size-degree <=K-k-j.
    # Thus degrees <=K-k in p and <=3K in r suffice for the composition.
    joint_tables = 0
    tail_min = None
    tail_max = None
    tail_neg = []
    def tail(suf,rpar):
        nonlocal joint_tables,tail_min,tail_max
        total = sum(suf)
        r0 = max(K+1,8+s-total)
        r0 += (rpar-r0)%2
        u = (s-total-rpar)%2
        tables = []
        coords = [(k,h) for k in range(1,K+1) for h in range(u,k+1,2)]
        if u==0:
            coords.insert(0,(0,0))  # Evaluate the empty prefix directly at F=x.
        for k,h in coords:
            p0 = base(u,k,0) if k else 0
            dp = K-k if k else 0
            layers = []
            for b in range(3*K+2):
                r = r0+2*b
                if k:
                    D = diff([apply(suf,p0+2*a,r,k,h) for a in range(dp+2)])
                    assert D[-1]==0,(s,suf,p0,r,k,h,D)
                    layers.append(D[:-1])
                else:
                    layers.append([apply(suf,0,r,0,0)])
            for a,seq in enumerate(zip(*layers)):
                D = diff(list(seq))
                assert D[-1]==0,(s,suf,r0,k,h,a,D)
                tables.append(((k,h,p0,a),D[:-1]))
                joint_tables += 1
        for shift in range(257):
            if all(min(D)>=0 for _,D in tables):
                anchor = r0+2*shift
                tail_min = anchor if tail_min is None else min(tail_min,anchor)
                tail_max = anchor if tail_max is None else max(tail_max,anchor)
                return anchor
            for key,D in tables:
                if next((x for x in reversed(D) if x),0)<0:
                    tail_neg.append((suf,rpar,r0,key,tuple(D)))
                    return None
            for _,D in tables:
                D[:] = [x+y for x,y in zip(D,D[1:])]+D[-1:]
        tail_neg.append((suf,rpar,"shift limit"))
        return None

    frontier = [()]
    start = monotonic()
    for depth in range(1,17):
        nxt = []
        singles = tails = 0
        before = joint_tables
        for ix,suf in enumerate(frontier):
            for rpar in (1,0):
                anchor = tail(suf,rpar)
                if anchor is None:
                    print("UNCERTIFIED UNBOUNDED BRANCH:",s,tail_neg[-1],flush=True)
                    anchor = 33+rpar
                else:
                    tails += 1
                for r in range(1 if rpar else 2,anchor,2):
                    if small(suf,r):
                        singles += 1
                    else:
                        nxt.append((r,)+suf)
            if monotonic()-start>105:
                print("TIME BUDGET, parity/depth/parents finished:",s,depth,ix+1,len(frontier),
                      "unresolved so far:",len(nxt),nxt[:12],flush=True)
                return
        print("parity/depth",s,depth,"parents",len(frontier),"pruned single sizes",singles,
              "joint tails",tails,"mixed Newton rows",joint_tables-before,
              "unresolved",len(nxt),"examples",sorted(nxt)[:20],flush=True)
        if not nxt:
            print("DONE parity",s,"all unbounded branches certified",not tail_neg,
                  "joint tables",joint_tables,"tail anchor range",(tail_min,tail_max),
                  "finite empty-prefix checks",checked_empty,"minimum",smallest_empty,flush=True)
            return
        frontier = nxt
    print("depth cap reached",s,len(frontier),flush=True)

for s in (0,1):
    experiment(s)
    col.cache_clear()
```
