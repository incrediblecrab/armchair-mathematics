```python
from itertools import combinations as C, permutations, product
from collections import defaultdict, Counter
from functools import lru_cache
from time import monotonic
from hashlib import sha256
import struct, zlib, base64
from pysat.solvers import Solver

# In the dual affine arrangement (p is the line at infinity), a blue
# wire traces a gallery in the red arrangement. Its states are subsets
# of red wires already crossed. A blue-blue vertex must be on an OPEN
# red edge, and every red vertex is traversed by precisely one gallery.
def pts(x): return tuple(i for i in range(x.bit_length()) if x>>i&1)
def mask(q): return sum(1<<i for i in q)

class F:
    def __init__(self): self.n=1; self.f=[[1]]
    def var(self): self.n+=1; return self.n
    def add(self,*l):
        if 1 not in l: self.f.append(tuple(x for x in l if x!=-1))
    def eq(self,u,v,*guard):
        self.add(*guard,-u,v); self.add(*guard,u,-v)
    def amo(self,l):
        for u,v in C(l,2): self.add(-u,-v)
    def one(self,l):
        self.add(*l); self.amo(l)
    def mux(self,c,u,v):
        if u==v: return u
        if c==1: return u
        if c==-1: return v
        if u==1 and v==-1: return c
        if u==-1 and v==1: return -c
        w=self.var(); self.eq(w,u,-c); self.eq(w,v,c); return w
    def prod(self,u,v):
        return self.mux(u,v,-v)
    def order(self,n):
        o={}
        for i,j in C(range(n),2):
            x=self.var(); o[i,j]=x; o[j,i]=-x
        for i,j,k in C(range(n),3):
            u,v,w=o[i,j],o[j,k],o[k,i]
            self.add(u,v,w); self.add(-u,-v,-w)
        return o

@lru_cache(None)
def autos(G,A):
    cells=defaultdict(list)
    for i in range(sum(g.bit_count() for g in G)):
        cells[next(g.bit_count() for g in G if g>>i&1),
              tuple(sorted(a.bit_count() for a in A if a>>i&1))].append(i)
    cells=list(cells.values()); ans=[]
    for pp in product(*(permutations(c) for c in cells)):
        g=list(range(sum(map(len,cells))))
        for c,q in zip(cells,pp):
            for i,j in zip(c,q): g[i]=j
        def image(x): return mask(g[i] for i in pts(x))
        if all(image(x) in G for x in G) and all(image(x) in A for x in A):
            ans.append(tuple(g))
    return ans

def mono(G,A):
    Fm=F(); v=Fm.var
    n=sum(g.bit_count() for g in G); M=len(A)
    cg={i:h for h,q in enumerate(G) for i in pts(q)}
    L=Fm.order(len(G)); T=Fm.order(M); Y={}
    for q in G:
        pp=pts(q)
        for (i,j),w in Fm.order(len(pp)).items(): Y[pp[i],pp[j]]=w
    cut=max(range(len(G)),key=lambda h:G[h].bit_count())
    for h in range(len(G)):
        if h!=cut: Fm.add(L[cut,h])
    aut=[g for g in autos(G,A) if all(G[cut]>>g[i]&1 for i in pts(G[cut]))]
    for i in range(n):
        for j in {g[i] for g in aut}-{i}:
            Fm.add(Y[i,j] if cg[i]==cg[j] else L[cg[i],cg[j]])
        aut=[g for g in aut if g[i]==i]
    ix={(i,j):h for h,q in enumerate(A) for i in pts(q) for j in pts(q) if i!=j}
    above={}
    for e,q in enumerate(A):
        for k in range(n):
            if q>>k&1: continue
            zz=[]
            for i in pts(q):
                zz.append(Y[i,k] if cg[i]==cg[k] else
                          Fm.mux(L[cg[i],cg[k]],T[ix[i,k],e],-T[ix[i,k],e]))
            above[e,k]=zz[0]
            for w in zz[1:]: Fm.eq(w,zz[0])
    support=sorted({abs(v) for d in (L,Y,above) for v in d.values() if abs(v)>1})
    sol=Solver(name="g4",bootstrap_with=Fm.f)
    try:
        while sol.solve():
            model=set(sol.get_model())
            order=tuple(sorted(range(len(G)),key=lambda i: sum(L[j,i] in model for j in range(len(G)) if j!=i)))
            zones=[]
            # Step = (set of wires crossed, set strictly below the step).
            steps=[(q,mask(i for i in range(n) if not q>>i&1 and above[e,i] not in model))
                   for e,q in enumerate(A)]
            for i in range(n):
                es=[e for e,q in enumerate(A) if q>>i&1]
                es.sort(key=lambda e:sum(T[d,e] in model for d in range(M) if d!=e))
                below=mask(k for k in range(n) if k!=i and
                           (Y[k,i] in model if cg[k]==cg[i] else L[cg[i],cg[k]] in model))
                row=[]
                for e in es:
                    row.extend((len(steps),e)); steps.append((1<<i,below))
                    assert below&~A[e]==steps[e][1]
                    below^=A[e]^(1<<i)
                row.append(len(steps)); steps.append((1<<i,below))
                zones.append(tuple(row))
            yield tuple(G[i] for i in order),tuple(steps),tuple(zones)
            sol.add_clause([-x if x in model else x for x in support])
    finally: sol.delete()

def gallery_formula(template,Z,unsafe=True):
    RG,steps,zones=template
    G,A=Z
    n=len(zones); m=sum(g.bit_count() for g in G); ALL=(1<<n)-1
    E=sum(q.bit_count()>1 for q,b in steps)
    Fm=F()
    group={j:h for h,g in enumerate(G) for j in pts(g)}
    redgroup={i:h for h,g in enumerate(RG) for i in pts(g)}
    ix={(i,j):h for h,q in enumerate(A) for i in pts(q) for j in pts(q) if i!=j}
    # The first red parallel family is also first in the merged order.
    slots=list(range(1,len(RG)+1))
    L=Fm.order(len(G)); Y={}
    for g in G:
        r=pts(g)
        for (i,j),v in Fm.order(len(r)).items(): Y[r[i],r[j]]=v
    aut=autos(G,A)
    for i in range(m):
        for j in {g[i] for g in aut}-{i}:
            Fm.add(Y[i,j] if group[i]==group[j] else L[group[i],group[j]])
        aut=[g for g in aut if g[i]==i]
    slot={}; gt={}
    for h in range(len(G)):
        for t in slots: slot[h,t]=Fm.var()
        Fm.one([slot[h,t] for t in slots])
        for r in range(len(RG)):
            z=gt[h,r]=1 if r==0 else Fm.var()
            for t in slots: Fm.add(-slot[h,t],z if r<t else -z)
    for h,k in C(range(len(G)),2):
        for r in range(len(RG)):
            Fm.add(-gt[h,r],gt[k,r],-L[h,k])
            Fm.add(gt[h,r],-gt[k,r],L[h,k])
    use=[[Fm.var() for u in steps] for j in range(m)]
    threshold={}
    for j in range(m):
        for i,row in enumerate(zones):
            le=[Fm.var() for _ in row[:-1]]+[1]
            threshold[i,j]=le
            prev=-1
            for u,cur in zip(row,le):
                Fm.add(-prev,cur)
                Fm.add(-use[j][u],-prev); Fm.add(-use[j][u],cur)
                Fm.add(prev,-cur,use[j][u]); prev=cur
    for e in range(E): Fm.one([use[j][e] for j in range(m)])
    if unsafe:
        for j in range(m): Fm.add(*use[j][:E])
    for t in slots:
        start=sum(RG[t:]); succ=defaultdict(list)
        for u,(q,b) in enumerate(steps): succ[(start^b)&~q].append(u)
        for j in range(m):
            s=slot[group[j],t]
            Fm.add(-s,*(use[j][u] for u in succ[0]))
            for u,(q,b) in enumerate(steps):
                out=((start^b)&~q)|q
                if out!=ALL: Fm.add(-s,-use[j][u],*(use[j][w] for w in succ[out]))
    flat_edge={}; own={}; side={}
    for f,q in enumerate(A):
        vv=[]
        for i in range(n):
            own[f,i]=Fm.var(); side[f,i]=Fm.var()
            ww=[]
            for u in zones[i][::2]:
                v=flat_edge[f,u]=Fm.var(); ww.append(v); vv.append(v)
                for j in pts(q): Fm.add(-v,use[j][u])
                Fm.add(-v,own[f,i])
                below=steps[u][1]
                for k in range(n):
                    if k==i: continue
                    side.setdefault((f,k),0)
            Fm.add(-own[f,i],*ww)
        Fm.one(vv)
        for (ff,u),v in flat_edge.items():
            if ff!=f: continue
            cross,below=steps[u]
            for k in range(n):
                if not cross>>k&1: Fm.add(-v,side[f,k] if below>>k&1 else -side[f,k])
    if unsafe:
        for i in range(n): Fm.add(*(own[f,i] for f in range(len(A))))
    for j in range(m):
        for i in range(n): Fm.amo([own[f,i] for f,q in enumerate(A) if q>>j&1])
    # At a blue-blue vertex the red edge gives the side of every red
    # wire. This fixes the crossing order of the two blues on each
    # other red wire, not just the fact that their paths share an edge.
    for i in range(n):
        o=Fm.order(m)
        for j,k in C(range(m),2):
            g,h=group[j],group[k]; r=redgroup[i]
            if g==h: d=-Fm.prod(Y[j,k],gt[g,r]); Fm.eq(o[j,k],d)
            else:
                f=ix[j,k]
                d=Fm.prod(Fm.prod(L[g,h],gt[g,r]),Fm.prod(gt[h,r],side[f,i]))
                Fm.eq(o[j,k],d,own[f,i])
            for a,b in zip(threshold[i,j][:-1],threshold[i,k][:-1]):
                Fm.add(-o[j,k],-b,a); Fm.add(o[j,k],-a,b)
    # Blue-only vertices on a common blue wire have chronology forced
    # by their red edges. Check block contiguity for the whole blue sweep.
    T=Fm.order(len(A))
    for f,g in permutations(range(len(A)),2):
        shared=A[f]&A[g]
        if not shared: continue
        j=pts(shared)[0]
        for i in range(n):
            d=-Fm.prod(side[f,i],gt[group[j],redgroup[i]])
            Fm.eq(T[f,g],d,-own[g,i])
    for f,q in enumerate(A):
        for k in range(m):
            if q>>k&1: continue
            tests=[]
            for j in pts(q):
                if group[j]==group[k]: tests.append(Y[j,k])
                else:
                    t=T[ix[j,k],f]
                    tests.append(Fm.mux(L[group[j],group[k]],t,-t))
            for x in tests[1:]: Fm.eq(tests[0],x)
    return Fm

def det(a,b,c):
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def st(p,P):
    G={mask(i for i,x in enumerate(P) if not det(p,q,x)) for q in P}
    A={mask(i for i,x in enumerate(P) if not det(q,r,x)) for q,r in C(P,2) if det(p,q,r)}
    return tuple(sorted(G)),tuple(sorted(A))
p=(1,0,0)
ctrl=(st(p,[(-1,0,1),(1,0,1),(0,-1,1),(0,0,1),(0,1,1)]),
      st(p,[(0,1,0),(-1,-2,1),(-1,2,1),(1,-2,1),(1,2,1)]))
for S,Z in (ctrl,ctrl[::-1]):
    for t in mono(*S):
        fm=gallery_formula(t,Z,False)
        with Solver(name='g4',bootstrap_with=fm.f) as sol:
            if sol.solve(): break
    else: raise AssertionError(("real control falsely excluded",S,Z))
print("Both directions of exact (1,5,5) coordinate control passed.",flush=True)

shards=[
("df0a00d97693c1b60ed4d65801759658231bd6fc70c9f56930b389a6af401d14",r"""c-mEyO-~b16o%h3cRKB~2rV;|k1}Y`Dj*9Zq?(isN)!wWWyO+2HvR|~8e<G0L>DG5#rOkiT)Odl=Pz)hdl!v~2^$liJFONMPv-VL?>YC}b8k=Tdg3&ub=_A%6`j?0ZP~tUCV?hcdu<HWYv)p@A&qKPVP8G6xisLrDwiuqwvc<S=-x5Ud9*d^n+>#LJ!G|`M+$QFv$pNfM(e#D4*O28e$4`%)<-MogzCDbJzcgpGfp)s?pl<q3wkGK&+OEq)37e+t%_vNYfCTCcZoEKtm^^4ia7qpd}LuUpxfR5bYJV|l4(RnufLX@Qq6M80OiQWmz}2bGe%0()P^3aY+cKiLtJZ|$*7j#8N}|k9P@0F6%yIdfx5QW3i$e|^s032pzjK7;Ck8$*?o@P0%p*2dcAweduR12uehii*0DQnrztux=Hll(udCX}d)N+Gb;uth?)6Rk(GFSfFq47%J$lD}xBZ>oRFu2t^&wZaVyvQL6*?BIxPFD=KfULEwGwiZJ9^A4qkOK{xVde6X|HcPs>J$cCC+k@zP9P{2~$e#%kz*koylj*teKlh+(7^#6rc<h7*_9os!)RjQm8`%W_SY*CZVAcHA>VdQKLj|2`xs8@x<scdW<(lA7alT`Th$~h6)VB2vng438YYm2Cp#U-3rQ3ff1-e4H8J94h^Q^|8f5PPeMcEFhws@@;6d|2&$061o-&0GCUc%8NQ6%4E+ywQD%4"""),
("7136c9c14a33c7945713170607c3aad0bcc30d9b43927f493da0f27338ad5567",r"""c-mc&KTE?<6vfYdNt&jusd-I`iVFU#wvL7@?ckpx2>A#OqTuF-P((z;O<cRWIqT@Gvx}2opo`$(;K@sCtHU9@-+A}s-Fxduv_c616kL4EYG|PXjV;(HBSHgT(lTrtr(<lLtcx><jM#gmuz)wQ3^~T<hJ_G|%u=Y*FUJZ6^jT5EELPCMTx`?t;*vS;fbQV}CF#q2EWBIzLvItCiEDg`5{FL4Z+Po2kwI=w_S?fhMVP@7Qk=B&wCvnK6Fa!ZqhZc3OYy`y>mO4c3kNtiFC5Zmr1Bt#ol$)gyG%UljMwMvV~l0w3KhBE%$bckra6ZcFFhMmST<AUwAlY^Px#II5>8%G7UfV?b_W!>u_8Pw<OW^Jqe4y}+?PvvREP<leP;N~@R{K=!)L}Md0-@F{{g*#UO-QiX);Zw$uwDwcOzs|@bCkrtUU|""")]
D={}; pairs=[]
for h,s in shards:
    raw=zlib.decompress(base64.b85decode(s)); assert sha256(raw).hexdigest()==h
    words=iter(struct.unpack("<"+"H"*(len(raw)//2),raw)); ids=[]
    for _ in range(next(words)):
        a=next(words); ids.append(a)
        G=[next(words) for _ in range(next(words))]; A=[next(words) for _ in range(next(words))]
        G.extend(1<<i for i in pts(511^sum(G)))
        for i,j in C(range(9),2):
            q=(1<<i)|(1<<j)
            if not any(x&q==q for x in G+A): A.append(q)
        D[a]=(tuple(sorted(G)),tuple(sorted(A)))
    pairs.extend((ids[a],ids[b]) for a,b in zip(words,words))
known={
4940:{5159,5163,13301,41165},5650:{5160,15362},7643:{5159,5162,5163,13301},
7867:{5159,5160,5162,5163},11306:{5162,5163,13301,15362},13298:{5639},
13962:{15362},14320:{5160,5162},15265:{15362},15360:{5159,5162,5163,15362},
25523:{5159,5160,5162,15362},13323:{4662},13342:{41165},15196:{4662},
15213:{41165},15291:{5159,5163,13301},15459:{4662},41166:{13341}}
pairs=[(a,b) for a,b in pairs if b not in known.get(a,())]
assert len(pairs)==69
start=monotonic(); cache={}; cap=100
from itertools import islice
for a in {i for q in pairs for i in q}:
    ts=list(islice(mono(*D[a]),cap+1))
    cache[a]=ts
print("Normalized one-color galleries: red template counts (101 means >=101)",
      sorted((a,len(ts)) for a,ts in cache.items()),flush=True)
cases=sorted(pairs,key=lambda q:(min(len(cache[i]) for i in q),q))
excluded=[]; unresolved=[]; stats=Counter()
for a,b in cases:
    if monotonic()-start>248: unresolved.append((a,b)); continue
    r,z=sorted((a,b),key=lambda i:len(cache[i]))
    complete=len(cache[r])<=cap; statuses=[]
    for t in cache[r]:
        if monotonic()-start>248: complete=False; break
        fm=gallery_formula(t,D[z])
        with Solver(name="cadical195",bootstrap_with=fm.f) as sol:
            sol.conf_budget(18000); ans=sol.solve_limited()
        statuses.append(ans); stats[str(ans)]+=1
        if ans is not False: break
    if complete and all(x is False for x in statuses):
        excluded.append((a,b))
    else: unresolved.append((a,b))
    if len(excluded)%10==1 and (a,b) in excluded:
        print("Exact new exclusions",len(excluded),"last pair",a,b,
              "templates exhausted",len(statuses),"time",round(monotonic()-start,1),flush=True)
print("Branch outcomes",dict(stats),"new all-template UNSAT pairs",len(excluded),excluded)
print("Not excluded",len(unresolved),unresolved,"elapsed",round(monotonic()-start,1))
```
