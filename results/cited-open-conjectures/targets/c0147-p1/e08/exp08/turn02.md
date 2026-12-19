```python
from collections import Counter, defaultdict
from itertools import accumulate, permutations
from math import factorial, prod
from time import monotonic

def cell_indices(s, k):
    return [w-j+k*(1+sum(y >= j for y in s[i+1:]))
            for i,w in enumerate(s) for j in range(1,w+1)]

def principal_bound(s, v, k):
    return prod(j+k*(v-i) for i,w in enumerate(s) for j in range(w))

def projection_plan(source, targets):
    v = len(targets[0])
    s = source+(0,)*(v-len(source))
    cap = tuple(accumulate(s))
    delta = tuple(range(v-1,-1,-1))
    perms = [(p, (-1)**sum(x<y for i,x in enumerate(p) for y in p[i+1:]))
             for p in permutations(delta) if p != delta]
    rows = {}
    def visit(a):
        if a == s or a in rows:
            return
        edges = {}
        for p,sign in perms:
            b = tuple(x+y-z for x,y,z in zip(a,delta,p))
            if min(b)<0:
                continue
            h = tuple(sorted(b,reverse=True))
            if any(x>y for x,y in zip(accumulate(h),cap)):
                continue
            assert h>a
            if h not in edges:
                edges[h] = [0,Counter()]
            edges[h][0] += sign
            for ij in zip(b,p):
                edges[h][1][ij] += sign
        rows[a] = [(h,z,[(i,j,c) for (i,j),c in w.items() if c])
                   for h,(z,w) in edges.items()]
        for h in edges:
            visit(h)
    for t in targets:
        visit(t)
    return s,sorted(rows.items(),reverse=True)

def evaluate(s, rows, targets, k, B, bracket):
    v = len(s)
    def eigen(a):
        return sum(1<<(B*(x+k*(v-i-1))) for i,x in enumerate(a))
    E = eigen(s)
    M = {s:prod(bracket(j) for j in cell_indices(s,k))}
    answer = {}
    for a,edges in rows:
        signed = 0
        buckets = defaultdict(int)
        for h,z,weights in edges:
            val = M[h]
            signed += z*val
            for i,j,c in weights:
                buckets[i+k*j] += c*val
        num = sum(x<<(B*e) for e,x in buckets.items())-E*signed
        den = E-eigen(a)
        shift = (den & -den).bit_length()-1
        assert num % (1<<shift) == 0
        M[a],rem = divmod(num>>shift,den>>shift)
        assert rem==0 and M[a]>=0
        if a in targets:
            answer[a] = M[a]+signed
    return [answer[t] for t in targets]

def decode(x,B,D):
    # Decode signed coefficients, not unsigned base-Q digits.
    Q = 1<<B
    byte_width = B//8
    raw = (x % (1<<(B*(D+1)))).to_bytes(byte_width*(D+1),'little')
    view = memoryview(raw)
    carry = 0
    a = []
    for pos in range(0,len(raw),byte_width):
        y = int.from_bytes(view[pos:pos+byte_width],'little')+carry
        carry = int(2*y>Q)
        a.append(y-carry*Q)
    assert (x>>(B*(D+1)))+carry==0 and a==a[::-1]
    return a

def multiply_bracket(a,j):
    b = []
    z = 0
    for i in range(len(a)+j-1):
        if i<len(a):
            z += a[i]
        if i>=j:
            z -= a[i-j]
        b.append(z)
    return b

for r in range(6,11):
    start = monotonic()
    mu = (2*r,r+3,r-1,r-2)
    nu = (2*r,r+2,r+1,r-3)
    targets = [(r,)*5,(r+1,r+1,r,r-1,r-1)]
    s,rows = projection_plan(mu,targets)
    stats = [[0]*4 for _ in targets]
    endpoints = [[] for _ in targets]
    for k in range(2,9):
        bound = factorial(5)*max(principal_bound(p,5,k) for p in (mu,nu))
        B = 8*((((2*bound).bit_length())+7)//8)
        Q = 1<<B
        br = lambda j: ((1<<(B*j))-1)//(Q-1)
        top = (r-1+3*k,r+3*k)
        bot = (r+2+4*k,r-3+2*k)
        cm,cn = cell_indices(mu,k),cell_indices(nu,k)
        assert Counter(cm+list(top))==Counter(cn+list(bot))
        D0,D = sum(j-1 for j in cm),sum(j-1 for j in cn)
        assert D==(7*r*r-15*r+14)//2+(11*r-5)*k
        for i,x in enumerate(evaluate(s,rows,targets,k,B,br)):
            y,rem = divmod(x*prod(map(br,top)),prod(map(br,bot)))
            assert rem==0
            a,b = decode(x,B,D0),decode(y,B,D)
            assert multiply_bracket(multiply_bracket(a,top[0]),top[1]) == \
                   multiply_bracket(multiply_bracket(b,bot[0]),bot[1])
            half = b[:D//2+1]
            data = [len(half),sum(z>0 for z in half),sum(z<0 for z in half),
                    sum(y<x for x,y in zip(half,half[1:]))]
            stats[i] = [u+v for u,v in zip(stats[i],data)]
            e = next((d for d,z in enumerate(half) if z),None)
            endpoints[i].append(None if e is None else (e,b[e]))
            if data[2]:
                d = next(d for d,z in enumerate(half) if z<0)
                print("HIT",nu,targets[i],k,d,b[d],flush=True)
            if r==10 and k in (2,8):
                print("example",r,k,targets[i],"D",D,
                      "leading",[] if e is None else b[e:e+5],
                      "mid",half[-1],"N(1)",sum(b),flush=True)
    print("r",r,"states",len(rows),"half/positive/negative/descents",stats,
          "leading",endpoints,"seconds",round(monotonic()-start,2),flush=True)
```
