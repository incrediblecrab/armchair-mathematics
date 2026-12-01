```python
from math import comb, factorial
from itertools import accumulate
from fractions import Fraction

N = 100
K = 2*N + 72
C = [[comb(i,j) for j in range(i+1)] for i in range(N+1)]
S = [[0]*(N+1) for _ in range(N+1)]
S[0][0] = 1
for b in range(1,N+1):
    for c in range(1,b+1):
        S[b][c] = c*S[b-1][c]+S[b-1][c-1]

def gamma(h):
    n = len(h)-1
    assert h == h[::-1]
    g = []
    for j in range(n//2+1):
        g.append(h[j]-sum(a*C[n-2*i][j-i] for i,a in enumerate(g)))
    return tuple(g)

samples = [[] for _ in range(N+1)]
for m in range(2,N+3):
    H,D,W = [[1]],[[0]],[1]
    power = [m**j for j in range(N+1)]
    for b in range(1,N+1):
        W = [(W[c-1] if c else 0)+((1+c*m)*W[c] if c<b else 0)
             for c in range(b+1)]
        h,e = [0]*(b+2),[0]*(b+2)
        for c in range(b):
            gap = b-c
            s = 1 if gap%2 else -1
            w = s*W[c]
            lost = s*S[b-1][c]*power[gap-1]
            passed = s*S[b-1][c-1]*power[gap] if c else 0
            for j,(hc,dc) in enumerate(zip(H[c],D[c])):
                v = w*hc
                f = lost*hc+passed*dc
                h[j] += v
                h[j+gap+1] -= v
                e[j] += f
                e[j+gap+1] -= f
        h = list(accumulate(h))[:b+1]
        h[b] += (-1)**b
        assert h.pop() == 0
        e = list(accumulate(e))[:b+1] if b>1 else [0]
        if b>1:
            assert e.pop() == 0
        H.append(h)
        D.append(e)
        if b>=2 and m<=b+2:
            samples[b].append((gamma([x-b*y for x,y in zip(h,e)]),gamma(h)))
        if (b,m)==(7,2):
            print("A_7^3(2): H* ascending", [x-4*y for x,y in zip(h,e)], flush=True)

fall = [[1]]
fac = [factorial(i) for i in range(N+1)]
for j in range(N):
    p = fall[-1]
    fall.append([a-j*b for a,b in zip([0]+p,p+[0])])

def interp(vals):
    v,out = list(vals),[0]*len(vals)
    for j in range(len(out)):
        a,rem = divmod(v[0],fac[j])
        assert rem == 0
        for i,s in enumerate(fall[j]):
            out[i] += a*s
        v = [b-a for a,b in zip(v,v[1:])]
    return out

def sign(p,q):
    # q is an integer encoding t=-q/2^K.
    if not q:
        return (p[0]>0)-(p[0]<0)
    trim = min((q & -q).bit_length()-1,K)
    n,s = q>>trim,K-trim
    v,shift = p[-1],0
    for j in range(len(p)-2,-1,-1):
        shift += s
        v = (p[j]<<shift)-n*v
    return (v>0)-(v<0)

def brackets(r,cols):
    d = (r-1)//2
    assert all(len(p)==d+1 and min(p[0],p[-1])>0 for p in cols)
    if not d:
        return []
    for sublog in (3,5,7):
        sub = 1<<sublog
        groups = [(1,[])]
        for exp in range(-2*r-4,13):
            for j in range(sub):
                q = (sub+j) << (K+exp-sublog)
                s = sign(cols[0],q)
                if s:
                    if groups[-1][0]!=s:
                        groups.append((s,[]))
                    groups[-1][1].append(q)
        if len(groups)!=d+1:
            continue
        bounds = [0]
        for i,(s,qs) in enumerate(groups[1:],1):
            order = (range(len(qs)) if i==d else
                     sorted(range(len(qs)),key=lambda j:abs(j-len(qs)//2)))
            for j in order:
                q = qs[j]
                if all(sign(p,q)==s for p in cols):
                    bounds.append(q)
                    break
            else:
                break
        if len(bounds)==d+1:
            return [(cols,a,b,(-1)**i)
                    for i,(a,b) in enumerate(zip(bounds,bounds[1:]))]
    raise ArithmeticError(("rank cuts",r))

def on_side(root,q,after):
    cols,a,b,s = root
    if q<=a:
        return not after
    if q>=b:
        return after
    wanted = -s if after else s
    return all(sign(p,q)==wanted for p in cols)

def separate(left,right):
    # Find one rational point between *every* left root and *every* right root.
    if left[2] <= right[1]:
        return (left[2]+right[1])//2
    lo,hi = left[1],right[2]
    while lo+1<hi:
        q = (lo+hi)//2
        after = on_side(left,q,True)
        before = on_side(right,q,False)
        if after and before:
            return q
        if not after and not before:
            return None
        if after:
            hi = q
        else:
            lo = q
    return None

prev = None
families = strict = gaps = 0
failures = []
for r in range(2,N+1):
    cols = []
    for end in (0,1):
        A = [interp(v) for v in zip(*(pair[end] for pair in samples[r][:r]))]
        assert [sum(a*r**i for i,a in enumerate(p)) for p in A] == list(samples[r][-1][end])
        cols.extend(zip(*A))
    cur = brackets(r,cols)
    families += r+1
    if prev is not None:
        roots = []
        for i,root in enumerate(cur):
            roots.append(root)
            if i<len(prev):
                roots.append(prev[i])
        sep = [separate(left,right) for left,right in zip(roots,roots[1:])]
        if None in sep:
            failures.append((r,[i for i,q in enumerate(sep) if q is None]))
        else:
            assert all(a<b for a,b in zip(sep,sep[1:]))
            strict += 1
            gaps += len(sep)
            if r in (8,50,75,100):
                f = lambda q: str(Fraction(q,1<<K))
                print("r vs r-1:",r,r-1,"strict separating gaps:",len(sep),
                      "first/last cut in q=-t:",f(sep[0]),f(sep[-1]),flush=True)
    prev = cur
print("ranks 2..100 families",families,"strict adjacent-rank comparisons",strict,
      "exact cross-rank gaps",gaps,"failed coefficient-cone comparisons",failures)
```
