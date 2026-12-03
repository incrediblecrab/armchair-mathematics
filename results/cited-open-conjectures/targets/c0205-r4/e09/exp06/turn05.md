```python
from itertools import combinations, permutations, product
from collections import Counter
from hashlib import sha256
from time import monotonic
from pysat.card import CardEnc
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
V = range(9)
X, Y = {1, 3, 4, 8}, {2, 5, 7}
E = [(u,v) for u in V for v in V if u != v and
     (u not in X or v not in Y or (u,v) == (1,5))]
M = len(E)
pid = E.index((1,5)) + 1
def mask(it):
    return sum(1 << i for i in it)
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

gs = []
for a,b,c in product(permutations((3,4,8)), permutations((0,6)), permutations((2,7))):
    g = list(V)
    for i,j in zip((3,4,8,0,6,2,7), a+b+c):
        g[i] = j
    gs.append((g, [mask(g[i] for i in bits(m)) for m in range(512)]))
orb = Counter()
for t in combinations(V,3):
    for h in combinations(sorted(set(V)-Y),3):
        T,H = mask(t),mask(h)
        orb[min((p[T],p[H]) for _,p in gs)] += 1
raw = []
for K in range(512):
    if K.bit_count() > 2:
        continue
    rem = 511 ^ K
    U = (rem-1) & rem
    while U:
        W = rem ^ U
        C = mask(i for i,(u,v) in enumerate(E) if U>>u&1 and W>>v&1)
        if not (C>>(pid-1)&1):
            raw.append((U,W,2-K.bit_count(),C))
        U = (U-1)&rem
rows = [mask(i for i,(a,b) in enumerate(E) if a==v) for v in V]
cols = [mask(i for i,(a,b) in enumerate(E) if b==v) for v in V]
oh = [M+1+i for i in V]
ih = [M+10+i for i in V]

def formula(T,H):
    cs = sorted({C for U,W,b,C in raw if min((T&U).bit_count(),(H&W).bit_count())<=b},
                key=lambda C:(C.bit_count(),C))
    contain = [0]*M
    for j,C in enumerate(cs):
        for i in bits(C):
            contain[i] |= 1<<j
    cuts,discard = [],0
    for j,C in enumerate(cs):
        if not discard>>j&1:
            cuts.append(C)
            sup = (1<<len(cs))-1
            for i in bits(C):
                sup &= contain[i]
            discard |= sup

    f = [[pid],[oh[1]],[ih[5]]]
    top = M+18
    tight = {}
    for v in V:
        f.append([oh[v],ih[v]])
        for end,supp,ports,hi,other,protected in (
            (0,rows[v],T,oh[v],ih[v],v==1),
            (1,cols[v],H,ih[v],oh[v],v==5)):
            ls = [i+1 for i in bits(supp)]
            q = 3-(ports>>v&1)
            f.extend(map(list,combinations(ls,len(ls)-q+1)))
            f.extend([-hi,*s] for s in combinations(ls,len(ls)-q))
            f.extend([hi,*(-x for x in s)] for s in combinations(ls,q+1))
            top+=1
            tight[end,v]=top
            f.append([-top,hi])
            if not protected:
                f.append([-top,-other])
            f.extend([-top,*(-x for x in s)] for s in combinations(ls,q+2))

    for g,p in gs:
        if p[T]!=T or p[H]!=H or g==list(V):
            continue
        xs=oh+ih+list(range(1,M+1))
        ys=[oh[g[v]] for v in V]+[ih[g[v]] for v in V]+[
            E.index((g[u],g[v]))+1 for u,v in E]
        prefix=[]
        for x,y in zip(xs,ys):
            if x!=y:
                f.append(prefix+[-x,y])
                top+=1
                f.append(prefix+[x,y,top])
                f.append(prefix+[-x,-y,top])
                prefix=[-top]

    f.extend([i+1 for i in bits(C)] for C in cuts)
    bad=[0]*M
    for i,(u,v) in enumerate(E):
        if i+1!=pid:
            top+=1
            bad[i]=top
            f.extend([[-top,i+1],[-top,oh[u]],[-top,ih[v]],
                      [-top,tight[0,u],tight[1,v]]])
    enc=CardEnc.atmost([x for x in bad if x], bound=3, top_id=top, encoding=1)
    f.extend(enc.clauses)
    top=enc.nv
    wit=[[] for _ in E]
    cache=[]
    with Minisat22(bootstrap_with=f) as probe:
        for C in cuts:
            do=[(r&~C).bit_count()+(T>>v&1) for v,r in enumerate(rows)]
            di=[(r&~C).bit_count()+(H>>v&1) for v,r in enumerate(cols)]
            if min(do+di)<3:
                continue
            for i in bits(C):
                u,v=E[i]
                if do[1]+(u==1)<4 or di[5]+(v==5)<4:
                    continue
                if any(do[w]+(w==u)==di[w]+(w==v)==3 for w in V):
                    continue
                neg=C^(1<<i)
                ass=[i+1,oh[u],ih[v]]+[-(j+1) for j in bits(neg)]
                ok,implied=probe.propagate(assumptions=ass)
                if not ok:
                    continue
                lits=set(implied+ass)
                pos=mask(x-1 for x in lits if 0<x<=M+18)
                minus=mask(-x-1 for x in lits if -M-18<=x<0)
                top+=1
                z=top
                wit[i].append(z)
                f.extend([-z,j+1] for j in bits(pos))
                f.extend([-z,-(j+1)] for j in bits(minus))
                # z is exactly this private crossing, not just an optional witness.
                f.append([z,*(-x for x in ass)])
                f.append([-z,-bad[i]])
                cache.append((i,z,pos,minus))
    for i,(u,v) in enumerate(E):
        if bad[i]:
            f.append([-(i+1),-oh[u],-ih[v],bad[i],*wit[i]])
    for i,z,pos,minus in cache:
        allowed=0
        for j,_,p,n in cache:
            if not (p&minus or n&pos):
                allowed |= 1<<j
        for j in bits(((1<<M)-1) & ~allowed & ~minus & ~(1<<(pid-1))):
            u,v=E[j]
            pre=(1<<j)|(1<<(oh[u]-1))|(1<<(ih[v]-1))
            if not pre&minus:
                f.append([-z,bad[j],*[-(k+1) for k in bits(pre&~pos)]])
    return f

def check_full(m,T,H):
    local=[e for i,e in enumerate(E,1) if i in m]
    ds=[mask(s) for j in range(3) for s in combinations(range(18),j)]
    F=(1<<18)-1
    def reach(adj,u,W):
        q=r=1<<u
        while q:
            b=q&-q
            q^=b
            n=adj[b.bit_length()-1]&W&~r
            r|=n
            q|=n
        return r
    t,h=list(bits(T)),list(bits(H))
    for tp,hp in product(permutations(t),permutations(h)):
        arcs=local+[(9+v,9+u) for u,v in local]+[(u,9+v) for u,v in zip(t,tp)]+[
            (9+u,v) for u,v in zip(h,hp)]
        out=[mask(v for a,v in arcs if a==u) for u in range(18)]
        inc=[mask(a for a,v in arcs if v==u) for u in range(18)]
        deg=[(a.bit_count(),b.bit_count()) for a,b in zip(inc,out)]
        assert all(min(d)>=3 and d!=(3,3) for d in deg)
        for s in ds:
            W=F^s
            u=(W&-W).bit_length()-1
            if reach(out,u,W)!=W or reach(inc,u,W)!=W:
                break
        else:
            bad=[]
            for u,v in arcs:
                out[u]^=1<<v
                if all(reach(out,u,F^s)>>v&1 for s in ds if not s&((1<<u)|(1<<v))):
                    bad.append((u,v))
                out[u]^=1<<v
            return (len(ds),out,deg,bad)
    return None

hard=[(26,11),(26,265),(26,25),(26,259),(26,266),(56,25),(280,11),
      (280,25),(26,26),(26,280),(280,26),(280,73),(280,280)]
order=hard+[p for p in sorted(orb,key=lambda k:(-orb[k],k)) if p not in hard]
assert len(order)==len(set(order))==210 and sum(orb.values())==1680
digest=sha256()
checks=0
done=set()
attainer=None
for j,(T,H) in enumerate(order):
    if monotonic()-start>252:
        break
    f=formula(T,H)
    with Glucose4(bootstrap_with=f,with_proof=True) as solver:
        solver.conf_budget(180000 if (T,H) in hard else 60000)
        ans=solver.solve_limited()
        if ans:
            attainer=check_full(set(solver.get_model()),T,H)
            print("budget 3 SAT",T,H,"full certificate (connectivity,masks,degrees,dispensable)",
                  attainer,flush=True)
            if attainer is not None:
                break
        elif ans is False:
            digest.update(("%d %d\n"%(T,H)).encode())
            with Minisat22(bootstrap_with=f) as ck:
                for line in list(solver.get_proof())+["0"]:
                    if line.startswith("d"):
                        continue
                    a=list(map(int,line.split()))
                    assert a.pop()==0
                    ok,_=ck.propagate(assumptions=[-x for x in a])
                    assert not ok or ck.get_status() is False
                    ck.add_clause(a)
                    digest.update((" ".join(map(str,a+[0]))+"\n").encode())
                    checks+=1
            done.add((T,H))
        if j<13 or (j+1)%25==0:
            print("orbit",j+1,T,H,"status",ans,"conflicts",solver.accum_stats()['conflicts'],
                  "elapsed",round(monotonic()-start,1),flush=True)
print("checked budget-3 UNSAT orbits",len(done),"labeled",sum(orb[p] for p in done),
      "RUP incl final",checks,"sha256",digest.hexdigest(),
      "previous 13 now unchecked",[p for p in hard if p not in done],
      "total now unchecked",[p for p in order if p not in done],
      "attainer",attainer,flush=True)
```
