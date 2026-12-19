```python
from itertools import combinations as C, permutations, product, islice
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
from hashlib import sha256
import struct, zlib, base64
import numpy as np
from pysat.solvers import Solver

# Enumerate the actual paths of an extra wire in a fixed one-color
# wiring. Test PAIRS of paths against all red wires simultaneously.
# If two nonparallel blues cross on an open red edge u, their order of
# intersection with every other red wire is constrained by u's sign vector.
def pts(x): return tuple(i for i in range(x.bit_length()) if x>>i&1)
def mask(it): return sum(1<<int(i) for i in it)
@lru_cache(None)
def autos(G,A):
    n=sum(x.bit_count() for x in G)
    cells=defaultdict(list)
    for i in range(n):
        cells[next(g.bit_count() for g in G if g>>i&1),
              tuple(sorted(a.bit_count() for a in A if a>>i&1))].append(i)
    cells=list(cells.values()); ans=[]
    for qq in product(*(permutations(c) for c in cells)):
        g=list(range(n))
        for c,q in zip(cells,qq):
            for i,j in zip(c,q): g[i]=j
        def image(x): return mask(g[i] for i in pts(x))
        if all(image(x) in G for x in G) and all(image(x) in A for x in A):
            ans.append(tuple(g))
    return ans

def templates(G,A):
    n=sum(x.bit_count() for x in G); M=len(A); nv=1; cnf=[[1]]
    def var():
        nonlocal nv
        nv+=1; return nv
    def order(n):
        o={}
        for i,j in C(range(n),2):
            v=var(); o[i,j]=v; o[j,i]=-v
        for i,j,k in C(range(n),3):
            u,v,w=o[i,j],o[j,k],o[k,i]
            cnf.extend(((u,v,w),(-u,-v,-w)))
        return o
    def mux(c,x,y):
        v=var(); cnf.extend(((-c,-v,x),(-c,v,-x),(c,-v,y),(c,v,-y)))
        return v
    cg={i:h for h,q in enumerate(G) for i in pts(q)}
    L=order(len(G)); T=order(M); Y={}
    for q in G:
        pp=pts(q)
        for (i,j),v in order(len(pp)).items(): Y[pp[i],pp[j]]=v
    cut=max(range(len(G)),key=lambda h:G[h].bit_count())
    for h in range(len(G)):
        if h!=cut: cnf.append((L[cut,h],))
    aut=[g for g in autos(G,A) if all(G[cut]>>g[i]&1 for i in pts(G[cut]))]
    for i in range(n):
        for j in {g[i] for g in aut}-{i}:
            cnf.append((Y[i,j] if cg[i]==cg[j] else L[cg[i],cg[j]],))
        aut=[g for g in aut if g[i]==i]
    ix={(i,j):h for h,q in enumerate(A) for i in pts(q) for j in pts(q) if i!=j}
    above={}
    for e,q in enumerate(A):
        for k in range(n):
            if q>>k&1: continue
            zz=[Y[i,k] if cg[i]==cg[k] else
                mux(L[cg[i],cg[k]],T[ix[i,k],e],-T[ix[i,k],e]) for i in pts(q)]
            above[e,k]=zz[0]
            for w in zz[1:]: cnf.extend(((w,-zz[0]),(-w,zz[0])))
    support=sorted({abs(v) for d in (L,Y,above) for v in d.values()})
    with Solver(name='g4',bootstrap_with=cnf) as sol:
        while sol.solve():
            m=set(sol.get_model())
            orderg=sorted(range(len(G)),key=lambda i:sum(L[j,i] in m for j in range(len(G)) if j!=i))
            steps=[(q,mask(i for i in range(n) if not q>>i&1 and above[e,i] not in m))
                   for e,q in enumerate(A)]
            zones=[]
            for i in range(n):
                es=sorted((e for e,q in enumerate(A) if q>>i&1),
                          key=lambda e:sum(T[d,e] in m for d in range(M) if d!=e))
                below=mask(k for k in range(n) if k!=i and
                           (Y[k,i] in m if cg[i]==cg[k] else L[cg[i],cg[k]] in m))
                row=[]
                for e in es:
                    row.extend((len(steps),e)); steps.append((1<<i,below))
                    assert below&~A[e]==steps[e][1]
                    below^=A[e]^(1<<i)
                row.append(len(steps)); steps.append((1<<i,below)); zones.append(row)
            yield tuple(G[h] for h in orderg),steps,zones
            sol.add_clause([-x if x in m else x for x in support])

def paths(t,max_owned,min_events=1):
    G,Q,Z=t; n=len(Z); ALL=(1<<n)-1; M=sum(q.bit_count()>1 for q,b in Q)
    pos={(i,u):h for i,row in enumerate(Z) for h,u in enumerate(row)}
    out=[]
    for s in range(1,len(G)+1):
        start=sum(G[s:]); succ=defaultdict(list)
        for u,(q,b) in enumerate(Q): succ[(start^b)&~q].append((u,q))
        def go(state,own,used,seq):
            if state==ALL:
                if own.bit_count()>=min_events:
                    rank=[None]*n
                    for u in seq:
                        for i in pts(Q[u][0]): rank[i]=pos[i,u]
                    out.append((s,own,used,tuple(rank),tuple(seq)))
                return
            for u,q in succ[state]:
                cost=q.bit_count() if u<M else 0
                if used+cost<=max_owned:
                    go(state|q, own|(1<<u) if u<M else own, used+cost,seq+(u,))
        go(0,0,0,())
    return out

def intset(arr):
    return int.from_bytes(np.packbits(arr,bitorder="little").tobytes(),"little")
def low(x):
    while x:
        t=x&-x; yield t.bit_length()-1; x^=t

# Cache binary compatibility as Python bit sets. For nonparallel blue
# wires j,k, with u their crossing edge, the required sign of x_ik-x_ij
# is sign(m_k-m_j)*sign(m_j-m_i)*sign(m_k-m_i)*sign(y_u-y_i(x_u)).
class Paths:
    def __init__(self,tmp,cap,min_events=1):
        self.G,self.Q,self.Z=tmp
        n=self.n=len(self.Z); self.M=sum(q.bit_count()>1 for q,b in self.Q)
        self.P=paths(tmp,cap,min_events)
        self.N=N=len(self.P); self.full=(1<<N)-1
        self.cost=np.array([p[2] for p in self.P],dtype=np.int16)
        self.slot=np.array([p[0] for p in self.P],dtype=np.int16)
        self.own=np.array([p[1] for p in self.P],dtype=np.int64)
        self.rank=np.array([p[3] for p in self.P],dtype=np.int16).reshape(N,n)
        self.smask=np.array([sum(self.G[:p[0]]) for p in self.P],dtype=np.int32)
        self.edgepaths={}
        for i,row in enumerate(self.Z):
            for k,u in enumerate(row[::2]): self.edgepaths[u]=intset(self.rank[:,i]==2*k)
        self.ecover=[intset((self.own&(1<<e))!=0) for e in range(self.M)]
        self.edges=tuple(sorted(self.edgepaths))
        self.memo={}
    def row(self,p):
        if p in self.memo: return self.memo[p]
        n=self.n; s,om,_,rk,_=self.P[p]; sm=int(self.smask[p])
        gt=np.zeros(self.N,dtype=np.int32); lt=gt.copy()
        for i,r in enumerate(rk):
            gt|=(self.rank[:,i]>r).astype(np.int32)<<i
            lt|=(self.rank[:,i]<r).astype(np.int32)<<i
        disjoint=(self.own&om)==0
        # Parallel lines: either intercept order, slope signs identical.
        par=disjoint&(self.slot==s)&((((gt&sm)|(lt&~sm))==0)|(((lt&sm)|(gt&~sm))==0))
        ep={}; union=0; ALL=(1<<n)-1
        for i,r in enumerate(rk):
            if r%2: continue
            u=self.Z[i][r]; below=self.Q[u][1]
            pat=(sm^self.smask^below)&ALL
            # pat = bit mask of positive expected signs for slope_k>slope_j.
            # The owner wire i has equal ranks and imposes no sign condition.
            cond=((self.slot>=s)&(((gt&~pat)|(lt&pat))==0)) | (
                   (self.slot<=s)&(((lt&~pat)|(gt&pat))==0))
            ok=intset(disjoint&(self.rank[:,i]==r)&cond)
            if ok: ep[u]=ok; union|=ok
        res=(intset(par),union,ep); self.memo[p]=res
        return res

def subsets_int(labels,q):
    return [labels[i] for i in pts(q)]

# Exhaustive finite-domain search. Choosing a blue vertex fixes a red
# edge common to every incident blue path. All decisions are disjunctions;
# a node/time bound only ever yields UNKNOWN.
def search(P,Z,deadline,maxnodes=30000,unsafe=True):
    G,A=Z; n=P.n; m=sum(x.bit_count() for x in G); mE=len(A)
    cg={i:h for h,q in enumerate(G) for i in pts(q)}
    ij={(i,j):f for f,q in enumerate(A) for i in pts(q) for j in pts(q) if i!=j}
    inc=[[f for f,q in enumerate(A) if q>>i&1] for i in range(m)]
    dg=[len(v) for v in inc]
    dom=[intset(P.cost<=n-d) for d in dg]
    edges=P.edges; eidx={u:z for z,u in enumerate(edges)}
    ereds=[pts(P.Q[u][0])[0] for u in edges]
    byred=[mask(k for k,i in enumerate(ereds) if i==r) for r in range(n)]
    fd=[(1<<len(edges))-1]*mE
    nodes=0
    def dfs(ds,fs,done,edone):
        nonlocal nodes
        nodes+=1
        if nodes>maxnodes or (nodes%32==1 and monotonic()>deadline): raise TimeoutError
        while True:
            if not all(ds) or not all(fs): return None
            changed=False
            for j in range(m):
                if ds[j].bit_count()!=1 or done>>j&1: continue
                p=ds[j].bit_length()-1; done|=1<<j
                par,non,ep=P.row(p)
                for k in range(m):
                    if j==k: continue
                    if cg[j]==cg[k]: ds[k]&=par
                    else:
                        f=ij[j,k]
                        eligible=[eidx[u] for u,q in ep.items() if q&ds[k]]
                        fs[f]&=mask(eligible)
                        ds[k]&=non
                    if not ds[k]: return None
                changed=True
            if not all(fs): return None
            for f,q in enumerate(fs):
                if q.bit_count()!=1 or edone>>f&1: continue
                idx=q.bit_length()-1; u=edges[idx]; red=ereds[idx]; edone|=1<<f
                for j in pts(A[f]):
                    ds[j]&=P.edgepaths[u]
                    if not ds[j]: return None
                    for g in inc[j]:
                        if g!=f: fs[g]&=~byred[red]
                changed=True
            if changed: continue
            # Unit support for each red vertex and each required unsafe red.
            for cov in P.ecover:
                jj=[j for j in range(m) if ds[j]&cov]
                if not jj: return None
                if len(jj)==1:
                    j=jj[0]; q=ds[j]&cov
                    if q!=ds[j]: ds[j]=q; changed=True
            if unsafe:
                for q in byred:
                    ff=[f for f in range(mE) if fs[f]&q]
                    if not ff: return None
                    if len(ff)==1:
                        f=ff[0]; d=fs[f]&q
                        if d!=fs[f]: fs[f]=d; changed=True
            # Maintain binary support on fixed edges even when that edge
            # was chosen before either of its incident paths.
            for j in low(done):
                ep=P.row(ds[j].bit_length()-1)[2]
                for f in inc[j]:
                    if not edone>>f&1: continue
                    u=edges[fs[f].bit_length()-1]
                    for k in pts(A[f]):
                        if k==j: continue
                        q=ds[k]&ep.get(u,0)
                        if not q: return None
                        if q!=ds[k]: ds[k]=q; changed=True
            if not changed: break
        if done==(1<<m)-1 and edone==(1<<mE)-1:
            return [d.bit_length()-1 for d in ds],[edges[d.bit_length()-1] for d in fs]
        choices=[(d.bit_count(),0,j,d) for j,d in enumerate(ds) if not done>>j&1]
        choices.extend((d.bit_count(),1,f,d) for f,d in enumerate(fs) if not edone>>f&1)
        _,event,k,d=min(choices)
        for v in low(d):
            ss=ds.copy(); ff=fs.copy(); (ff if event else ss)[k]=1<<v
            ans=dfs(ss,ff,done,edone)
            if ans is not None: return ans
        return None
    try: sol=dfs(dom,fd,0,0)
    except TimeoutError: return "UNKNOWN",nodes,None
    return ("path-feasible" if sol else "UNSAT"),nodes,sol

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
    for t in templates(*S):
        P=Paths(t,5,0)
        # Safe blues might duplicate paths that own no event; allowed.
        state,nn,sol=search(P,Z,monotonic()+5,unsafe=False)
        if state=="path-feasible": break
    else: raise AssertionError("coordinate control lost")
print("Both rational controls passed joint path-pair sign test.",flush=True)

shards=[
("df0a00d97693c1b60ed4d65801759658231bd6fc70c9f56930b389a6af401d14",r"""c-mEyO-~b16o%h3cRKB~2rV;|k1}Y`Dj*9Zq?(isN)!wWWyO+2HvR|~8e<G0L>DG5#rOkiT)Odl=Pz)hdl!v~2^$liJFONMPv-VL?>YC}b8k=Tdg3&ub=_A%6`j?0ZP~tUCV?hcdu<HWYv)p@A&qKPVP8G6xisLrDwiuqwvc<S=-x5Ud9*d^n+>#LJ!G|`M+$QFv$pNfM(e#D4*O28e$4`%)<-MogzCDbJzcgpGfp)s?pl<q3wkGK&+OEq)37e+t%_vNYfCTCcZoEKtm^^4ia7qpd}LuUpxfR5bYJV|l4(RnufLX@Qq6M80OiQWmz}2bGe%0()P^3aY+cKiLtJZ|$*7j#8N}|k9P@0F6%yIdfx5QW3i$e|^s032pzjK7;Ck8$*?o@P0%p*2dcAweduR12uehii*0DQnrztux=Hll(udCX}d)N+Gb;uth?)6Rk(GFSfFq47%J$lD}xBZ>oRFu2t^&wZaVyvQL6*?BIxPFD=KfULEwGwiZJ9^A4qkOK{xVde6X|HcPs>J$cCC+k@zP9P{2~$e#%kz*koylj*teKlh+(7^#6rc<h7*_9os!)RjQm8`%W_SY*CZVAcHA>VdQKLj|2`xs8@x<scdW<(lA7alT`Th$~h6)VB2vng438YYm2Cp#U-3rQ3ff1-e4H8J94h^Q^|8f5PPeMcEFhws@@;6d|2&$061o-&0GCUc%8NQ6%4E+ywQD%4"""),
("7136c9c14a33c7945713170607c3aad0bcc30d9b43927f493da0f27338ad5567",r"""c-mc&KTE?<6vfYdNt&jusd-I`iVFU#wvL7@?ckpx2>A#OqTuF-P((z;O<cRWIqT@Gvx}2opo`$(;K@sCtHU9@-+A}s-Fxduv_c616kL4EYG|PXjV;(HBSHgT(lTrtr(<lLtcx><jM#gmuz)wQ3^~T<hJ_G|%u=Y*FUJZ6^jT5EELPCMTx`?t;*vS;fbQV}CF#q2EWBIzLvItCiEDg`5{FL4Z+Po2kwI=w_S?fhMVP@7Qk=B&wCvnK6Fa!ZqhZc3OYy`y>mO4c3kNtiFC5Zmr1Bt#ol$)gyG%UljMwMvV~l0w3KhBE%$bckra6ZcFFhMmST<AUwAlY^Px#II5>8%G7UfV?b_W!>u_8Pw<OW^Jqe4y}+?PvvREP<leP;N~@R{K=!)L}Md0-@F{{g*#UO-QiX);Zw$uwDwcOzs|@bCkrtUU|""")]
D={}
for h,s in shards:
    raw=zlib.decompress(base64.b85decode(s)); assert sha256(raw).hexdigest()==h
    words=iter(struct.unpack("<"+"H"*(len(raw)//2),raw))
    for _ in range(next(words)):
        a=next(words); G=[next(words) for _ in range(next(words))]; A=[next(words) for _ in range(next(words))]
        G.extend(1<<i for i in pts(511^sum(G)))
        for i,j in C(range(9),2):
            q=(1<<i)|(1<<j)
            if not any(x&q==q for x in G+A): A.append(q)
        D[a]=tuple(sorted(G)),tuple(sorted(A))
pairs=[(4940,11296),(4940,11301),(4940,13335),(4940,15362),(5597,15362),(7643,15362),(7867,15357),(7867,15362),(11306,11296),(11306,13335),(13962,11296),(13962,11301),(14320,15357),(14320,15362),(15360,5639),(15360,13973),(15459,15362),(15587,15362),(4940,4935),(4940,13973),(4940,15209),(11306,4935),(11306,13966),(11306,13973),(13342,13973),(13962,4935),(13975,13973),(13975,41165),(15213,13973),(4940,13966),(13342,13341),(13962,13966),(13975,13341),(15213,13341),(5597,5163),(15459,5163),(5597,5159),(5597,5162)]
start=monotonic()
types={i:list(templates(*D[i])) for i in {x for p in pairs for x in p}}
excluded=[]; pending=[]; cnt=Counter(); maxp=0
for a,b in pairs:
    if monotonic()-start>235: pending.append((a,b)); continue
    for r,z in sorted(((a,b),(b,a)),key=lambda v:len(types[v[0]])):
        if monotonic()-start>235: break
        cap=9-min(sum(q>>i&1 for q in D[z][1]) for i in range(9))
        for t in types[r]:
            P=Paths(t,cap); maxp=max(maxp,P.N)
            state,nn,sol=search(P,D[z],min(start+239,monotonic()+2),3500)
            cnt[state]+=1
            if state!="UNSAT": break
        else:
            excluded.append((a,b)); break
    if (a,b) not in excluded: pending.append((a,b))
    if (len(excluded)+len(pending))%5==0:
        print("Prefix",len(excluded)+len(pending),"excluded",len(excluded),"max paths",maxp,
              "branch outcomes",dict(cnt),"seconds",round(monotonic()-start,1),flush=True)
print("All-template exclusions",len(excluded),excluded)
print("Not excluded",len(pending),pending,"branch outcomes",dict(cnt),"elapsed",round(monotonic()-start,1))
```
