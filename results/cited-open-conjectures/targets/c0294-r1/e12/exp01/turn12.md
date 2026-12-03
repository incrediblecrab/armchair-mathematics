```python
from itertools import combinations, permutations, product, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from fractions import Fraction as Q
from math import comb
from hashlib import sha256
from pathlib import Path
from tempfile import NamedTemporaryFile
from zipfile import ZipFile, ZIP_DEFLATED
import json
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# Retain a replayable certificate, not just solver statuses or trace hashes.
# Independently regenerate both structural checks with a common encoding.
def cycles(s):
    left=(1<<len(s))-1
    n=0
    while left:
        u=(left&-left).bit_length()-1
        n+=1
        while left>>u&1:
            left^=1<<u
            u=s[u]
    return n

@lru_cache(None)
def improving(mult):
    g=[]
    for m in mult:
        h=len(g)
        g.extend(h+(j+1)%m for j in range(m))
    return tuple(p for p in permutations(range(len(g)))
                 if all(i!=j for i,j in enumerate(p)) and
                 cycles([g[j] for j in p])<sum(m>0 for m in mult))

def encode(lengths):
    P=IDPool()
    n=sum(lengths); V=range(n); B=[]; start=0
    for m in lengths:
        B.append(tuple(range(start,start+m))); start+=m
    s=tuple(v for D in B for v in D[1:]+D[:1])
    pred=tuple(s.index(u) for u in V)
    e={(u,v):P.id() for u in V for v in V if u!=v}
    c=[[P.id() for _ in range(5)] for u in V]
    F=[]
    for u in V:
        F.append(c[u])
        F.extend([-x,-y] for x,y in combinations(c[u],2))
        for j in range(1,5):
            F.append([-c[u][j]]+[c[v][j-1] for v in range(u)])
    for j in range(5):
        F.extend(CardEnc.atmost([r[j] for r in c],4,vpool=P,
                                encoding=EncType.seqcounter).clauses)
    for u,v in combinations(V,2):
        f,g=e[u,v],e[v,u]
        F.append([-f,-g])
        for j in range(5):
            F.extend(([-c[u][j],-c[v][j],-f],[-c[u][j],-c[v][j],-g],
                      [-c[u][j],c[v][j],f,g]))
    fixed={e[u,s[u]] for u in V}
    if len(B)==2:
        A,D=B
        fixed.update([e[D[0],A[0]],e[D[1],A[-1]]])
        opts=[]
        for u in A:
            for v in D:
                z=P.id()
                F.extend(([-z,e[u,v]],[-z,e[s[u],pred[v]]]))
                opts.append(z)
        F.append(opts)
    else:
        for A,D in zip(B,B[1:]+B[:1]):
            for u in A:
                for v in D:
                    for j in range(5):
                        F.append([-e[v,u],-c[s[v]][j],c[pred[u]][j]])
    F.extend([x] for x in sorted(fixed))
    counts=Counter()
    for k in (2,3,4):
        for mult in product(range(k+1),repeat=len(B)):
            if sum(mult)!=k or any(m>len(D) for m,D in zip(mult,B)): continue
            pp=improving(mult)
            if not pp: continue
            for pieces in product(*(combinations(D,m) for D,m in zip(B,mult))):
                T=sum(pieces,())
                for p in pp:
                    arcs=[(u,s[T[j]]) for u,j in zip(T,p)]
                    if any(u==v for u,v in arcs): continue
                    q=list(s)
                    for u,v in arcs: q[u]=v
                    assert sorted(q)==list(V) and cycles(q)<len(B)
                    F.append([-e[u,v] for u,v in arcs if e[u,v] not in fixed])
                    counts[k]+=1
    return F,e,fixed,B,P.top,dict(counts)

def findcycle(out,S):
    root=(S&-S).bit_length()-1
    @lru_cache(None)
    def dfs(u,rem):
        if not rem: return () if out[u]>>root&1 else None
        opts=out[u]&rem
        while opts:
            z=opts&-opts; opts-=z; v=z.bit_length()-1
            r=dfs(v,rem^z)
            if r is not None: return (v,)+r
        return None
    r=dfs(root,S^(1<<root)); dfs.cache_clear()
    return None if r is None else (root,)+r

def unit_conflict(F):
    # Independent terminal check, including cases already contradictory
    # at level zero before the incremental solver prints an empty clause.
    vals={}
    changed=True
    while changed:
        changed=False
        for cl in F:
            remaining=[]
            for z in cl:
                if abs(z) not in vals: remaining.append(z)
                elif vals[abs(z)]==(z>0): break
            else:
                if not remaining: return True
                if len(remaining)==1:
                    z=remaining[0]; vals[abs(z)]=z>0; changed=True
    return False

def verify(F,proof):
    learned=[]
    with Solver(name='m22',bootstrap_with=F) as ck:
        for line in proof:
            if line.startswith('d'): continue
            q=list(map(int,line.split())); assert q.pop()==0
            if not q: break
            if ck.get_status() is False: break
            ok,_=ck.propagate(assumptions=[-z for z in q])
            assert not ok
            learned.append(q); ck.add_clause(q)
    assert unit_conflict(F+learned)
    return learned+[[]]

def text(clauses):
    return ''.join(' '.join(map(str,c))+(' ' if c else '')+'0\n' for c in clauses)

def certify(lens,archive):
    F,e,fixed,B,nvar,switches=encode(lens)
    n=sum(lens); full=(1<<n)-1; paths=[]
    with Solver(name='g4',bootstrap_with=F,with_proof=True) as sl:
        while sl.solve():
            M=set(z for z in sl.get_model() if z>0)
            out=[sum(1<<v for v in range(n) if u!=v and e[u,v] in M)
                 for u in range(n)]
            sets=[full]
            if len(B)==3:
                sets=[sum(1<<v for D in pair for v in D)
                      for pair in combinations(B,2)]+sets
            path=None
            for S in sets:
                path=findcycle(out,S)
                if path is not None: break
            assert path is not None,("no Hamilton blocker",lens,out)
            assert len(set(path))==S.bit_count() and set(path)=={v for v in range(n) if S>>v&1}
            arcs=tuple(zip(path,path[1:]+path[:1]))
            assert all(out[u]>>v&1 for u,v in arcs)
            cl=[-x for x in sorted({e[u,v] for u,v in arcs}-fixed)]
            F.append(cl); sl.add_clause(cl); paths.append(path)
        proof=verify(F,sl.get_proof() or [])
    name='-'.join(map(str,lens))
    cnf=(f'p cnf {nvar} {len(F)}\n'+text(F)).encode()
    rup=text(proof).encode()
    archive.writestr(name+'.cnf',cnf)
    archive.writestr(name+'.rup',rup)
    return dict(lengths=lens,blockers=paths,switches=switches,
                rup_additions=len(proof),cnf_sha256=sha256(cnf).hexdigest(),
                rup_sha256=sha256(rup).hexdigest())

pairs=[(a,n-a) for n in (*range(6,18),20) for a in range(3,n//2+1)]
triples=[(a,b,n-a-b) for n in (*range(9,18),20) for a in range(3,n//3+1)
         for b in range(a,(n-a)//2+1)]
assert (len(pairs),len(triples))==(50,57)
with NamedTemporaryFile(dir='.',prefix='k4-structural-',suffix='.zip',delete=False) as tmp:
    target=Path(tmp.name)
t0=monotonic()
with ZipFile(target,'w',compression=ZIP_DEFLATED,compresslevel=2) as archive:
    manifest=[]
    for group in (pairs,triples):
        rows=[certify(t,archive) for t in group]
        print("replayed",len(rows),"length types; dynamically verified cycles",
              sum(len(r['blockers']) for r in rows),"verified RUP additions including empty",
              sum(r['rup_additions'] for r in rows),flush=True)
        manifest.extend(rows)
    archive.writestr('manifest.json',json.dumps(manifest,separators=(',',':')))
print("certificate",target.name,"bytes",target.stat().st_size,
      "sha256",sha256(target.read_bytes()).hexdigest(),"seconds",round(monotonic()-t0,1),flush=True)

# Independently verify sharpness of the FINAL bound using actual local
# orientations rather than a relaxation of the non-Hamiltonian family.
W=(0,0,3,6,14,22,30,38,75)
records=[
    ('111e151d1be10d70bd173e01e111e111e111e111',0x111f,0x1eeef,Q(4205,6144)),
    ('11ee1b17e2e213f1f3e12e11c333a3336333c333',0x333f,0x1cccf,Q(407,6144)),
    ('ffffffffffff0ff0ff0ff0ff00ff00ff00ff0000',0x1,0xfffff,Q(5,8192))]
E=[(u,v) for u,v in combinations(range(20),2) if u//4!=v//4]
def features(h):
    return (sum(h),)+tuple(sum((i-j)*h[i] for i in range(j+1,9)) for j in range(8))
budget=features(tuple(Q(20*comb(16,8+i)*(1+(i!=0)),65536) for i in range(9)))
spent=[Q(0)]*9
for hexword,S,T,z in records:
    bits=int(hexword,16); assert bits.bit_length()<=len(E)
    out=[0]*20
    for k,(u,v) in enumerate(E):
        if not(bits>>k&1): u,v=v,u
        out[u]|=1<<v
    N=0
    for u in range(20):
        if S>>u&1: N|=out[u]
    assert not (T&N) and S.bit_count()+T.bit_count()==21 and N.bit_count()<S.bit_count()
    h=tuple(sum(abs(o.bit_count()-8)==i for o in out) for i in range(9))
    assert sum(x*y for x,y in zip(h,W))==75
    for j,v in enumerate(features(h)): spent[j]+=v*z
    print("sharp Hall example |S|,|N+(S)|",S.bit_count(),N.bit_count(),"N+ mask",hex(N),"hist",h)
mu=Q(20*sum(comb(16,i)*W[abs(i-8)] for i in range(17)),65536*75)
assert all(x<=y for x,y in zip(spent,budget)) and sum(z for _,_,_,z in records)==mu
print("exact primal=dual",str(mu),"binomial success fraction",str(1-mu))

# Exact stronger, finite-r fraction for the original first open instance.
r=11
def con(p,q):
    f=[0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q): f[i+j]+=x*y
    return f
tab=[[comb(a,j)*comb(r-a,4-j) if j<=a and 4-j<=r-a else 0
      for j in range(5)] for a in range(r+1)]
scores=[]
for A in combinations_with_replacement(range(r+1),4):
    if sum(A)!=2*r: continue
    f=con(con(tab[A[0]],tab[A[1]]),con(tab[A[2]],tab[A[3]]))
    assert sum(f)==comb(r,4)**4
    scores.append((sum(x*W[abs(j-8)] for j,x in enumerate(f)),A))
best=max(x for x,A in scores)
fail=Q(20*best,75*comb(r,4)**4)
total=comb(r,4)**5
print("r=11",len(scores),"profiles; maximizers",[A for x,A in scores if x==best],
      "success fraction >=",str(1-fail),"successful selections >=",
      total-(total*fail).__floor__(),"of",total,flush=True)
```
