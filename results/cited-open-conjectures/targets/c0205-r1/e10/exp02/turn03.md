```python
from itertools import combinations
from collections import Counter
from hashlib import sha256
from time import monotonic
from pysat.solvers import Glucose3, Minisat22

def bits(m):
    while m:
        v = m & -m
        yield v.bit_length() - 1
        m ^= v

def tr(a, p):
    return tuple(sum(1 << i for i,r in enumerate(a) if r >> j & 1) for j in range(p))

def unions(a):
    t = [0] * (1 << len(a))
    for w in range(1,len(t)):
        t[w] = t[w & (w-1)] | a[(w & -w).bit_length()-1]
    return t

def code(adj, color):
    def rooted(u, parent):
        return color[u] + '(' + ''.join(sorted(rooted(v,u) for v in bits(adj[u]) if v != parent)) + ')'
    return min(rooted(i,-1) for i in range(len(adj)))

def components():
    levels = [(0,)]
    tab = {}
    for p in range(1,9):
        nxt = {}
        for a in levels:
            if p < 8:
                for u in range(p):
                    b = list(a) + [1 << u]
                    b[u] |= 1 << p
                    nxt.setdefault(code(b,['']*(p+1)),tuple(b))
            if p-1 + sum(r.bit_count()==1 for r in a) > 9:
                continue
            c = [-1]*p
            c[0] = 0
            stack = [0]
            while stack:
                u=stack.pop()
                for v in bits(a[u]):
                    if c[v]<0:
                        c[v]=1-c[u]
                        stack.append(v)
            keys = [code(a,[str(i^j) for i in c]) for j in range(2)]
            for j in range(2):
                U,V = ([i for i in range(p) if c[i]==z] for z in (j,1-j))
                rows=tuple(sum(1<<l for l,v in enumerate(V) if a[u]>>v&1) for u in U)
                tab.setdefault(keys[j],(keys[1-j],len(U),len(V),rows))
        levels = list(nxt.values())
    return tab

tab = components()
keys = sorted(tab)
def shapes(x,y,h):
    def rec(pre,start,a,b,t):
        if t==0:
            if a or b: return
            if x==y and pre>tuple(sorted(tab[k][0] for k in pre)): return
            rows=[]; shift=0
            for k in pre:
                _,_,q,r=tab[k]
                rows.extend(m<<shift for m in r)
                shift+=q
            yield pre,tuple(rows)
            return
        if not t<=a+b<=t*8: return
        for i in range(start,len(keys)):
            k=keys[i]
            _,p,q,_=tab[k]
            if p<=a and q<=b:
                yield from rec(pre+(k,),i,a-p,b-q,t-1)
    yield from rec((),0,y,x,14-h)

def verify_unsat(cnf):
    with Glucose3(bootstrap_with=cnf,with_proof=True) as s:
        assert not s.solve()
        proof=s.get_proof()
    added=0
    with Minisat22() as c:
        consistent=all(c.add_clause(cl,no_return=False) for cl in cnf)
        for line in list(proof)+['0']:
            if line.startswith('d'): continue
            vec=list(map(int,line.split()))
            assert vec[-1]==0
            cl=vec[:-1]
            if consistent:
                assert not c.propagate(assumptions=[-i for i in cl])[0], ('not RUP',cl)
            added+=1
            if not cl: break
            if consistent: consistent=c.add_clause(cl,no_return=False)
        else:
            raise AssertionError('no terminal conflict')
    return added,sha256(repr(proof).encode()).hexdigest()

def local(G):
    p=len(G); allp=(1<<p)-1
    ug=unions(G)
    edges=[(u,v) for u,row in enumerate(G) for v in bits(row)]
    eid={e:i for i,e in enumerate(edges)}
    top=0
    def new():
        nonlocal top
        top+=1
        return top
    A=[[new() if i!=j else 0 for j in range(p)] for i in range(p)]
    M=[new() for _ in G]
    cnf=[]
    def leq(v,k):
        if k<0: cnf.append([])
        elif k<len(v): cnf.extend([[-j for j in c] for c in combinations(v,k+1)])
    def geq(v,k): leq([-j for j in v],len(v)-k)
    leq(M,3); geq(M,3)
    for i in range(p):
        geq([v for v in A[i] if v],4-G[i].bit_count())
        col=[A[j][i] for j in range(p) if j!=i]+[M[i]]
        leq(col,3); geq(col,3)
    # No preliminary size, degree, or complement-side filter on witness sets.
    # Enumerate every shore subset, and every possible internal boundary budget.
    opts={}
    for w in range(1,allp+1):
        cap=allp^w; g=ug[w].bit_count()
        if not 1<=g<=3 or cap.bit_count()<3-g: continue
        mask=sum(1<<eid[i,j] for i in bits(w) for j in bits(G[i]&~ug[w^(1<<i)]))
        if not mask: continue
        for B in combinations(bits(cap),3-g):
            T=cap^sum(1<<v for v in B)
            rect=(w,T) if T else (0,0)
            opts[rect]=opts.get(rect,0)|mask
    flags=[[] for _ in edges]
    for (w,T),mask in sorted(opts.items()):
        f=new()
        cnf.extend([[-f,-A[i][j]] for i in bits(w) for j in bits(T)])
        for k in bits(mask): flags[k].append(f)
    score=[new() for _ in edges]
    cnf.extend([[-s]+fs for s,fs in zip(score,flags)])
    valid={}; extra=0
    with Minisat22(bootstrap_with=cnf) as sl:
        while sl.solve():
            pos={v for v in sl.get_model() if v>0}
            a=tuple(sum(1<<j for j,v in enumerate(r) if v in pos) for r in A)
            m=sum(1<<i for i,v in enumerate(M) if v in pos)
            out,inc=unions(a),unions(tr(a,p))
            bad=[]
            for w in range(1,allp+1):
                cap=allp^w
                b=out[w]&cap
                if b.bit_count()+ug[w].bit_count()<3:
                    bad.append([A[i][j] for i in bits(w) for j in bits(cap^b)])
                b=inc[w]&cap
                if b.bit_count()+(m&w).bit_count()<3:
                    bad.append([A[i][j] for i in bits(cap^b) for j in bits(w)]
                               +[M[j] for j in bits(w&~m)])
            if bad:
                extra+=len(bad)
                cnf.extend(bad)
                for c in bad: sl.add_clause(c)
                continue
            mask=0
            for w in range(1,allp+1):
                if (out[w]&~w).bit_count()+ug[w].bit_count()!=3: continue
                for i in bits(w):
                    for j in bits(G[i]&~ug[w^(1<<i)]):
                        mask |= 1<<eid[i,j]
            assert not any(mask&~old==0 for old in valid)
            valid[mask]=(a,m)
            block=[v for i,v in enumerate(score) if not mask>>i&1]
            cnf.append(block)
            sl.add_clause(block)
    maxi={m:v for m,v in valid.items() if not any(n!=m and m&~n==0 for n in valid)}
    adds,dig=verify_unsat(cnf)
    return edges,maxi,(len(cnf),adds,extra,sha256(repr(cnf).encode()).hexdigest(),dig)

def audit(D,x):
    n=len(D); alln=(1<<n)-1; rev=tr(D,n)
    for i in range(n):
        assert D[i]>>i&1==0
        assert (D[i].bit_count()==3,rev[i].bit_count()==3)==(i<x,i>=x)
    SS=[sum(1<<v for v in s) for j in range(3) for s in combinations(range(n),j)]
    def reach(a,u,live):
        seen=todo=1<<u
        while todo:
            b=todo&-todo
            new=a[b.bit_length()-1]&live&~seen
            todo=(todo^b)|new
            seen|=new
        return seen
    def passes(a):
        b=tr(a,n)
        return sum(all(reach(t,(live&-live).bit_length()-1,live)==live for t in (a,b))
                   for s in SS for live in [alln^s])
    assert passes(D)==len(SS)==106
    W=[]; removed=0
    for u,r in enumerate(D):
        for v in bits(r):
            a=list(D); a[u]^=1<<v
            if passes(a)==106:
                assert u>=x and v<x
                removed+=1
            elif u>=x and v<x:
                for s in SS:
                    if s & ((1<<u)|(1<<v)): continue
                    L=reach(a,u,alln^s)
                    if not L>>v&1:
                        W.append((u,v,L,s))
                        break
                else: assert False
    return W,removed

start=monotonic()
for x,y,h in ((7,7,10),(7,7,11),(6,8,11)):
    hist=Counter(); shoremax=Counter()
    total=[0]*3
    manifest=sha256(); best=-1; witness=None; local_proofs=0
    for key,H in shapes(x,y,h):
        J=tr(H,x)
        E,P,pa=local(H); F,Q,pb=local(J)
        local_proofs+=2
        for i in range(3): total[i]+=pa[i]+pb[i]
        epos={e:k for k,e in enumerate(E)}
        shift=[epos[v,u] for u,v in F]
        sc=-1; bc=None
        for a in P:
            for b in Q:
                c=a|sum(1<<shift[i] for i in bits(b))
                if c.bit_count()>sc:
                    sc=c.bit_count(); bc=(a,b)
        hist[sc]+=1
        if bc is not None:
            shoremax[max(m.bit_count() for m in P),max(m.bit_count() for m in Q)]+=1
        manifest.update(repr((key,H,sorted(P),sorted(Q),pa,pb,sc)).encode()+b'\n')
        if sc>best:
            best=sc
            matY,mY=P[bc[0]]; matR,mX=Q[bc[1]]
            D=list(tr(matR,x))+[(r<<x)|g for r,g in zip(matY,H)]
            for u,v in zip(bits(mX),bits(mY)): D[u]|=1<<(x+v)
            W,nrem=audit(D,x)
            assert len(W)==sc and sc+nrem==h
            witness=(D,W,nrem)
    print('PROFILE',x,y,h,'shape_maximum_histogram',sorted(hist.items()),
          'shore_maximum_pairs',sorted(shoremax.items()),'max',best,
          'independent_RUP_checks',local_proofs,'sum_CNF_clauses_RUP_additions_lazy_cuts',total,
          'manifest',manifest.hexdigest(),'seconds_since_start',round(monotonic()-start,2),flush=True)
    print('literal_106_and_all_arcs_attainer_(rows,heavy_witnesses,removable)',witness,flush=True)
```
