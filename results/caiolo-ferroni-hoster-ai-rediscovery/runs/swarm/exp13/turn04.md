```python
from math import comb
from time import monotonic

start = monotonic()
N = 125
K = 8*(((N+2)*(1+(2*N+3).bit_length())+7)//8)
X = 1 << K
D, A, B, rows = {}, {}, {}, {}

def row(a,b):
    if not a:
        rows[b] = []
        for j in range(b+1):
            m = b-j
            v = [comb(b,j)*comb(m,i) for i in range(m+1)]
            rows[b].append(([w*3**i for i,w in enumerate(v)], [w*3**m for w in v]))
    else:
        def ext(p,c):
            return [c*p[0],*(c*v+w for v,w in zip(p[1:],p)),p[-1]]
        rows[b] = [(ext(j,1),ext(s,2)) for j,s in rows[b]]
    return rows[b]

def numerator(w,d):
    y = (w << ((d+1)*K))-w
    return y if d%2 else -y

def div(v):
    q,r = divmod(v,X-1)
    assert r == 0
    return q

def compute(a,b,n):
    J,S,U,V = ([0]*(n+1) for _ in range(4))
    for j,(jj,ss) in enumerate(row(a,b)):
        m = b-j
        for i,(w,s) in enumerate(zip(jj,ss)):
            d = n-i-2*j
            if d:
                J[d] += w*D[i,j]
                S[d] += s*A[i,j]
        if m:
            i = a+m
            u = comb(b,j)*3**m
            U[m] += u*B[i,j]
            V[m] += u*D[i,j]
    D[a,b] = ((-1)**n << (n*K)) + div(sum(numerator(J[d],d) for d in range(1,n+1)))
    J[0] = V[0] = D[a,b]
    A[a,b] = ((-1)**(n+1) << ((n+1)*K)) + div(
        sum(numerator(S[d],d) for d in range(1,n+1)) +
        sum(numerator(w,d+1) for d,w in enumerate(J)))
    B[a,b] = div(sum(numerator(U[d],d) for d in range(1,n+1)) -
                 sum(numerator(w,d+1) for d,w in enumerate(V)))

def gamma(a,b,n):
    v = A[a,b]+B[a,b]
    width = K//8
    buf = v.to_bytes((n+1)*width,'little')
    p = [int.from_bytes(buf[i:i+width],'little') for i in range(0,len(buf),width)]
    assert p==p[::-1] and p[0]==2**a*3**b-2**b
    g = []
    for k in range(n//2+1):
        g.append(p[k]-sum(c*comb(n-2*j,k-j) for j,c in enumerate(g)))
    assert min(g)>0
    return g[::-1]

def sign(g,m,e):
    y = g[0]
    if e>=0:
        u = m<<e
        for c in g[1:]:
            y = y*u+c
    else:
        for i,c in enumerate(g[1:],1):
            y = m*y+(c<<(-e*i))
    return (y>0)-(y<0)

def propose(g,n):
    d = len(g)-1
    for k in (2,3,4,5,6,7):
        w = 1<<k
        runs = []
        for e in range(2*n.bit_length()+3,-n-18,-1):
            for m in range(2*w-1,w-1,-1):
                s = sign(g,-m,e-k)
                if s:
                    if not runs or runs[-1][0]!=s:
                        runs.append((s,[]))
                    runs[-1][1].append((-m,e-k))
        if len(runs)==d+1:
            return [(-1,2*n.bit_length()+5),
                    *(v[len(v)//2] for s,v in runs[1:-1]), (0,0)]

def sorted_roots(gs,k,left,right):
    # All polynomials have exactly one zero in this shared cell.
    l,e1 = left
    r,e2 = right
    e = min(e1,e2)
    sleft = (-1)**(len(gs[0])-1-k)
    def split(ids,l,r,e,level):
        if len(ids)<2:
            return [ids]
        if level>95:
            return [ids]
        m = l+r
        less,equal,more = [],[],[]
        for i in ids:
            s = sign(gs[i],m,e-1)
            (more if s==sleft else less if s else equal).append(i)
        return ((split(less,2*l,m,e-1,level+1) if less else []) +
                ([equal] if equal else []) +
                (split(more,m,2*r,e-1,level+1) if more else []))
    return split(list(range(len(gs))),l<<(e1-e),r<<(e2-e),e,0)

cases = roots = common = up = down = tied_or_unresolved = 0
checked_cells = monotone_cells = 0
first_down = first_nonmonotone = None
for n in range(N+1):
    gs,bs = [],[]
    for b in range(n//2+1):
        a = n-2*b
        compute(a,b,n)
        if a>=2 and b>=1 and 2*a+3*b>14:
            gs.append(gamma(a,b,n))
            bs.append(b)
    if not gs:
        continue
    pts = propose(gs[len(gs)//2],n)
    d = n//2
    if not pts or not all(sign(g,*pt)==(-1)**(d-i)
                           for g in gs for i,pt in enumerate(pts)):
        print("common grid not certified at",n,flush=True)
        break
    cases += len(gs)
    roots += d*len(gs)
    common += 1
    if len(gs)>1:
        for k in range(d):
            order = sorted_roots(gs,k,pts[k],pts[k+1])
            pos = {i:j for j,batch in enumerate(order) for i in batch}
            movements = [pos[i+1]-pos[i] for i in range(len(gs)-1)]
            pu = sum(v>0 for v in movements)
            pd = sum(v<0 for v in movements)
            up += pu
            down += pd
            tied_or_unresolved += len(movements)-pu-pd
            checked_cells += 1
            monotone_cells += max(pu,pd)==len(movements)
            if pd and first_down is None:
                first_down = (n,k+1,bs[next(i for i,v in enumerate(movements) if v<0)])
            if pu and pd and first_nonmonotone is None:
                first_nonmonotone = (n,k+1,[[bs[i] for i in batch] for batch in order])
    if n in (30,60,90,100,110,120,N) or monotonic()-start>242:
        print("through degree",n,"cases",cases,"simple negative gamma roots",roots,
              "ranks sharing separators",common,"adjacent-split root movements toward/away/unresolved",
              (up,down,tied_or_unresolved),"strictly monotone cells / checked",(monotone_cells,checked_cells),
              "first away (degree,root index from left,b)",first_down,
              "first mixed (degree,root index,b in root order)",first_nonmonotone,
              "seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>242:
        break
```
