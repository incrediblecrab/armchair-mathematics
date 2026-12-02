```python
from itertools import combinations
from collections import Counter
from hashlib import sha256
from time import monotonic
import networkx as nx
from pysat.solvers import Minisat22, Glucose3

def bits(w):
    while w:
        b=w&-w
        yield b.bit_length()-1
        w^=b

def tr(a,n):
    return tuple(sum(1<<i for i,r in enumerate(a) if r>>j&1) for j in range(n))

def unions(a):
    t=[0]*(1<<len(a))
    for w in range(1,len(t)):
        t[w]=t[w&(w-1)]|a[(w&-w).bit_length()-1]
    return t

# Include even the forests that violate the previously used charge bound.
cat={}
for n in range(1,13):
    for G in (nx.nonisomorphic_trees(n) if n>1 else [nx.empty_graph(1)]):
        col=nx.single_source_shortest_path_length(G,0)
        def canon(s):
            def rooted(v,p):
                return str((col[v]+s)%2)+'('+''.join(sorted(rooted(u,v) for u in G[v] if u!=p))+')'
            return min(rooted(v,None) for v in G)
        k=(canon(0),canon(1))
        for s in (0,1):
            a,b=([v for v in G if col[v]%2==z] for z in (s,1-s))
            H=tuple(sum(1<<j for j,v in enumerate(b) if G.has_edge(u,v)) for u in a)
            cat.setdefault(k[s],(k[1-s],len(a),len(b),H))
keys=sorted(cat,key=lambda k:(cat[k][1]+cat[k][2],k))

def forests(x,y,h):
    def rec(pre,i,p,q,c):
        if not c:
            if p or q or (x==y and sorted(pre)>sorted(cat[k][0] for k in pre)): return
            H=[]; offset=0
            for k in pre:
                _,_,b,r=cat[k]
                H.extend(z<<offset for z in r); offset+=b
            yield pre,tuple(H)
            return
        for j in range(i,len(keys)):
            k=keys[j]; _,a,b,r=cat[k]
            if (a+b)*c>p+q: break
            if a<=p and b<=q: yield from rec(pre+(k,),j,p-a,q-b,c-1)
    yield from rec((),0,y,x,14-h)

def rectangles(G,eid):
    p=len(G); allp=(1<<p)-1; U=unions(G); opt={}
    for w in range(1,allp+1):
        cap=allp^w; g=U[w].bit_count(); b=3-g
        if not 1<=g<=3 or b>cap.bit_count(): continue
        if any(G[i].bit_count()+w.bit_count()-1+b<4 for i in bits(w)): continue
        z=cap.bit_count()-b
        if z and (cap.bit_count()<3 or z<g): continue
        es=sum(1<<eid[i,j] for i in bits(w) for j in bits(G[i]&~U[w^(1<<i)]))
        if es:
            for B in combinations(bits(cap),b):
                T=cap^sum(1<<i for i in B)
                key=(w,T) if T else (0,0)
                opt[key]=opt.get(key,0)|es
    return opt

def masks_for(D):
    n=len(D); alln=(1<<n)-1
    rev=tr(D,n)
    def reach(A,u,live):
        seen=todo=1<<u
        while todo:
            b=todo&-todo
            f=A[b.bit_length()-1]&live&~seen
            todo=(todo^b)|f; seen|=f
        return seen
    def passes(A):
        B=tr(A,n); ok=0
        for s in (0,*(1<<i for i in range(n)),*((1<<i)|(1<<j) for i,j in combinations(range(n),2))):
            live=alln^s; u=(live&-live).bit_length()-1
            ok+=all(reach(t,u,live)==live for t in (A,B))
        return ok
    assert passes(D)==106
    W=[]; rem=[]
    assert not any(D[i]>>i&1 or min(D[i].bit_count(),rev[i].bit_count())!=3
                   or D[i].bit_count()==rev[i].bit_count()==3 for i in range(n))
    for u,r in enumerate(D):
        for v in bits(r):
            d=list(D); d[u]^=1<<v
            heavy=r.bit_count()>3 and rev[v].bit_count()>3
            if passes(d)==106:
                assert heavy
                rem.append((u,v))
            elif heavy:
                for i,j in combinations((i for i in range(n) if i not in (u,v)),2):
                    s=(1<<i)|(1<<j); L=reach(d,u,alln^s)
                    if not L>>v&1:
                        W.append((u,v,L,s)); break
    return W,rem

def rup(cnf):
    with Glucose3(bootstrap_with=cnf,with_proof=True) as s:
        assert not s.solve()
        proof=s.get_proof() or []
    adds=0
    with Minisat22() as c:
        consistent=all(c.add_clause(cl,no_return=False) for cl in cnf)
        for line in [*proof,'0']:
            if line.startswith('d'): continue
            v=list(map(int,line.split())); assert v.pop()==0
            if consistent: assert not c.propagate(assumptions=[-i for i in v])[0]
            adds+=1
            if not v: break
            if consistent: consistent=c.add_clause(v,no_return=False)
    return adds,sha256(repr(cnf).encode()).hexdigest(),sha256(repr(proof).encode()).hexdigest()

def optimize(H,J,opts,up,best):
    h=sum(r.bit_count() for r in H)
    if up<=best: return best,None,('structural',up)
    top=0
    def new():
        nonlocal top
        top+=1
        return top
    cnf=[]; models=[]; flags=[[] for _ in range(h)]
    def leq(L,k):
        if k<0: cnf.append([])
        elif k<len(L): cnf.extend([[-j for j in c] for c in combinations(L,k+1)])
    def geq(L,k): leq([-j for j in L],len(L)-k)
    for G,o in zip((H,J),opts):
        p=len(G); A=[[new() if i!=j else 0 for j in range(p)] for i in range(p)]
        M=[new() for i in range(p)]
        leq(M,3); geq(M,3)
        for i in range(p):
            geq([v for v in A[i] if v],4-G[i].bit_count())
            col=[A[j][i] for j in range(p) if j!=i]+[M[i]]
            leq(col,3); geq(col,3)
        for (w,T),mask in o.items():
            f=new()
            cnf.extend([[-f,-A[i][j]] for i in bits(w) for j in bits(T)])
            for e in bits(mask): flags[e].append(f)
        models.append((G,unions(G),A,M))
    score=[]
    for fs in flags:
        if fs:
            s=new(); score.append(s); cnf.append([-s]+fs)
    calls=cuts=0; att=None
    with Minisat22(bootstrap_with=cnf) as sl:
        while best<up:
            off=len(cnf)
            geq(score,best+1)
            for cl in cnf[off:]: sl.add_clause(cl)
            while True:
                calls+=1
                if not sl.solve():
                    return best,att,('RUP',up,calls,cuts,*rup(cnf))
                pos=set(v for v in sl.get_model() if v>0)
                bad=[]; mat=[]; match=[]; witnessed=0
                for (G,ug,A,M),o in zip(models,opts):
                    p=len(G); allp=(1<<p)-1
                    r=tuple(sum(1<<j for j,v in enumerate(row) if v in pos) for row in A)
                    m=sum(1<<i for i,v in enumerate(M) if v in pos)
                    out,inc=unions(r),unions(tr(r,p))
                    mat.append(r); match.append(m)
                    for w in range(1,allp+1):
                        cap=allp^w
                        b=out[w]&cap
                        if b.bit_count()+ug[w].bit_count()<3:
                            bad.append([A[i][j] for i in bits(w) for j in bits(cap^b)])
                        b=inc[w]&cap
                        if b.bit_count()+(m&w).bit_count()<3:
                            bad.append([A[i][j] for i in bits(cap^b) for j in bits(w)]+
                                       [M[j] for j in bits(w&~m)])
                    for (w,T),mask in o.items():
                        if not out[w]&T: witnessed|=mask
                if bad:
                    cnf.extend(bad); cuts+=len(bad)
                    for cl in bad: sl.add_clause(cl)
                    continue
                sc=witnessed.bit_count(); assert best<sc<=up
                x=len(J)
                D=list(tr(mat[1],x))+[(r<<x)|g for r,g in zip(mat[0],H)]
                for i,j in zip(bits(match[1]),bits(match[0])): D[i]|=1<<(x+j)
                W,rem=masks_for(D)
                assert len(W)==sc and sc+len(rem)==h
                att=(D,W,rem); best=sc
                print('new_attainer',x,len(H),h,best,att,flush=True)
                break
    return best,att,('attained_upper',up)

seeds=[
    [70,1029,73,4144,8232,70,19,11008,10880,1031,4248,4392,1360,2720],
    [42,25,208,515,100,1092,14,6912,143,2433,12336,13328,11280,864],
    [38,100,50,273,4105,14,14464,519,9729,9473,2136,4264,2248,1808],
]
for (x,y,h,nsh),D0 in zip(((7,7,10,646),(7,7,11,1016),(6,8,11,1602)),seeds):
    start=monotonic(); W,rem=masks_for(D0); best=len(W); assert best==2 and best+len(rem)==h
    hist=Counter(); statuses=Counter(); pending=Counter(); digest=sha256(); adds=calls=cuts=0
    for key,H in forests(x,y,h):
        J=tr(H,x)
        E=[(i,j) for i,r in enumerate(H) for j in bits(r)]
        assert len(E)==h
        eid={e:i for i,e in enumerate(E)}
        o=rectangles(H,eid),rectangles(J,{(j,i):k for (i,j),k in eid.items()})
        sup=0
        for lib in o:
            for m in lib.values(): sup|=m
        up=sup.bit_count(); hist[up]+=1
        if monotonic()-start>85 and up>best:
            pending[up]+=1; continue
        best,att,info=optimize(H,J,o,up,best); statuses[info[0]]+=1
        if info[0]=='RUP': calls+=info[2]; cuts+=info[3]; adds+=info[4]
        digest.update(repr((key,H,best,info)).encode()+b'\n')
    assert sum(hist.values())==nsh
    print('UNRESTRICTED_FOREST_PROFILE',x,y,h,'shapes',nsh,'separate_support_upper',sorted(hist.items()),
          'attained',best,'record_upper_certificates',dict(statuses),'RUP_additions',adds,'lazy_cuts',cuts,
          'SAT_calls',calls,'unresolved_upper',sorted(pending.items()),'manifest',digest.hexdigest(),
          'seconds',round(monotonic()-start,2),flush=True)
```
