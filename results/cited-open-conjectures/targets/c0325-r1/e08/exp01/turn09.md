```python
from itertools import combinations as C, permutations, product
from collections import defaultdict, Counter
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
import struct, zlib, base64
from pysat.solvers import Solver

# Decone the dual arrangement at p. Every nonparallel same-color pair
# has a known crossing event. Use one common chronology for those events;
# infer the position of each red-blue crossing relative to that chronology.
shards = [
("df0a00d97693c1b60ed4d65801759658231bd6fc70c9f56930b389a6af401d14",
r"""c-mEyO-~b16o%h3cRKB~2rV;|k1}Y`Dj*9Zq?(isN)!wWWyO+2HvR|~8e<G0L>DG5#rOkiT)Odl=Pz)hdl!v~2^$liJFONMPv-VL?>YC}b8k=Tdg3&ub=_A%6`j?0ZP~tUCV?hcdu<HWYv)p@A&qKPVP8G6xisLrDwiuqwvc<S=-x5Ud9*d^n+>#LJ!G|`M+$QFv$pNfM(e#D4*O28e$4`%)<-MogzCDbJzcgpGfp)s?pl<q3wkGK&+OEq)37e+t%_vNYfCTCcZoEKtm^^4ia7qpd}LuUpxfR5bYJV|l4(RnufLX@Qq6M80OiQWmz}2bGe%0()P^3aY+cKiLtJZ|$*7j#8N}|k9P@0F6%yIdfx5QW3i$e|^s032pzjK7;Ck8$*?o@P0%p*2dcAweduR12uehii*0DQnrztux=Hll(udCX}d)N+Gb;uth?)6Rk(GFSfFq47%J$lD}xBZ>oRFu2t^&wZaVyvQL6*?BIxPFD=KfULEwGwiZJ9^A4qkOK{xVde6X|HcPs>J$cCC+k@zP9P{2~$e#%kz*koylj*teKlh+(7^#6rc<h7*_9os!)RjQm8`%W_SY*CZVAcHA>VdQKLj|2`xs8@x<scdW<(lA7alT`Th$~h6)VB2vng438YYm2Cp#U-3rQ3ff1-e4H8J94h^Q^|8f5PPeMcEFhws@@;6d|2&$061o-&0GCUc%8NQ6%4E+ywQD%4"""),
("7136c9c14a33c7945713170607c3aad0bcc30d9b43927f493da0f27338ad5567",
r"""c-mc&KTE?<6vfYdNt&jusd-I`iVFU#wvL7@?ckpx2>A#OqTuF-P((z;O<cRWIqT@Gvx}2opo`$(;K@sCtHU9@-+A}s-Fxduv_c616kL4EYG|PXjV;(HBSHgT(lTrtr(<lLtcx><jM#gmuz)wQ3^~T<hJ_G|%u=Y*FUJZ6^jT5EELPCMTx`?t;*vS;fbQV}CF#q2EWBIzLvItCiEDg`5{FL4Z+Po2kwI=w_S?fhMVP@7Qk=B&wCvnK6Fa!ZqhZc3OYy`y>mO4c3kNtiFC5Zmr1Bt#ol$)gyG%UljMwMvV~l0w3KhBE%$bckra6ZcFFhMmST<AUwAlY^Px#II5>8%G7UfV?b_W!>u_8Pw<OW^Jqe4y}+?PvvREP<leP;N~@R{K=!)L}Md0-@F{{g*#UO-QiX);Zw$uwDwcOzs|@bCkrtUU|""")]
def pts(x): return tuple(i for i in range(x.bit_length()) if x>>i&1)
def parse(h,s):
    raw=zlib.decompress(base64.b85decode(s))
    assert sha256(raw).hexdigest()==h
    words=iter(struct.unpack('<'+'H'*(len(raw)//2),raw)); D={}
    for _ in range(next(words)):
        a=next(words); G=[next(words) for _ in range(next(words))]
        A=[next(words) for _ in range(next(words))]
        G.extend(1<<i for i in pts(511^sum(G)))
        for i,j in C(range(9),2):
            x=(1<<i)|(1<<j)
            if not any(x&m==x for m in G+A): A.append(x)
        D[a]=(tuple(sorted(G)),tuple(sorted(A)))
    ids=list(D)
    return D,[(ids[i],ids[j]) for i,j in zip(words,words)]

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
        def image(x): return sum(1<<g[i] for i in pts(x))
        if all(image(x) in G for x in G) and all(image(x) in A for x in A):
            ans.append(tuple(g))
    return ans

class Model:
    def __init__(self,S,Z,unsafe=True):
        self.n=1; f=self.f=[[1]]
        def var():
            self.n+=1; return self.n
        def add(*q):
            if 1 not in q: f.append(tuple(x for x in q if x!=-1))
        def eq(x,y,*g):
            add(*g,-x,y); add(*g,x,-y)
        def one(q):
            add(*q); f.extend((-x,-y) for x,y in C(q,2))
        def order(n):
            o={}
            for i,j in C(range(n),2):
                v=var(); o[i,j]=v; o[j,i]=-v
            for i,j,k in C(range(n),3):
                x,y,z=o[i,j],o[j,k],o[k,i]
                f.extend(((x,y,z),(-x,-y,-z)))
            return o
        def mux(c,x,y):
            if x==y: return x
            v=var(); eq(v,x,-c); eq(v,y,c); return v
        R=sum(g.bit_count() for g in S[0]); N=R+sum(g.bit_count() for g in Z[0])
        sets=(tuple(range(R)),tuple(range(R,N))); color=lambda i:int(i>=R)
        G=[tuple(i+off for i in pts(x)) for (gs,A),off in ((S,0),(Z,R)) for x in gs]
        group={i:h for h,q in enumerate(G) for i in q}
        E=[tuple(i+off for i in pts(x)) for (gs,A),off in ((S,0),(Z,R)) for x in A]
        M=len(E); L=order(len(G)); T=order(M); Y={}
        for q in G:
            for (i,j),v in order(len(q)).items(): Y[q[i],q[j]]=v
        # A generic vertical direction can be chosen immediately before
        # this particular parallel family, with no change in pencils.
        cut=max(range(len(S[0])),key=lambda h:len(G[h]))
        for h in range(len(G)):
            if h!=cut: add(L[cut,h])
        for off,(gs,A) in ((0,S),(R,Z)):
            good=autos(gs,A)
            if off==0: good=[g for g in good if all(g[i] in G[cut] for i in G[cut])]
            for ii in range(sum(g.bit_count() for g in gs)):
                i=ii+off
                for jj in {g[ii] for g in good}-{ii}:
                    j=jj+off; add(Y[i,j] if group[i]==group[j] else L[group[i],group[j]])
                good=[g for g in good if g[ii]==ii]
        pl={}; ow={}; atend=defaultdict(list)
        for e,q in enumerate(E):
            for i,j in C(q,2): pl[i,j]=pl[j,i]=e
            opp=sets[1-color(q[0])]
            one([ow.setdefault((e,j),var()) for j in opp])
            for i in q: atend[i].append(e)
        if unsafe:
            for i in range(N): add(*(v for (e,j),v in ow.items() if j==i))
        slack=R*(N-R)-sum(map(len,E))
        if slack<0: add()
        for (e,i),v in ow.items():
            if len(E[e])+len(atend[i])>len(sets[1-color(i)]): add(-v)
        @lru_cache(None)
        def above(e,i,j):
            # Strict y_i < y_j at event e, for two same-color wires
            # not crossing there. If slope_j>slope_i, j lies above i
            # exactly when their crossing has already taken place.
            if i>j: return -above(e,j,i)
            if group[i]==group[j]: return Y[i,j]
            h=pl[i,j]; assert h!=e
            return mux(L[group[i],group[j]],T[h,e],-T[h,e])
        side={}
        for e,q in enumerate(E):
            c=color(q[0]); anchors=sets[c]; opp=sets[1-c]
            for j in anchors:
                if j not in q:
                    s=above(e,q[0],j)
                    for i in q[1:]: eq(s,above(e,i,j))
            for j in opp:
                # Meaningful when j is not the owner: event below wire j.
                s=side[e,j]=var()
                for k in opp:
                    if k!=j: eq(s,above(e,k,j),-ow[e,k])
        for i in sets[0]:
            for j in sets[1]:
                es=atend[i]+atend[j]; records=[]; own=[]
                for e in es:
                    other=j if color(E[e][0])==0 else i
                    own.append(ow[e,other])
                f.extend((-u,-v) for u,v in C(own,2))
                if not slack or (unsafe and (len(atend[i])==len(sets[1])-2
                                          or len(atend[j])==len(sets[0])-2)):
                    add(*own)
                for e,t in zip(es,own):
                    s=side[e,j] if color(E[e][0])==0 else -side[e,i]
                    # If not tied: before[e] iff x_e < x_ij.
                    early=mux(L[group[i],group[j]],-s,s)
                    before,after=var(),var()
                    eq(before,early,t); eq(after,-early,t)
                    add(-t,-before); add(-t,-after)
                    records.append((before,after))
                for u,v in C(range(len(es)),2):
                    x=T[es[u],es[v]]; p,q=records[u]; r,s=records[v]
                    add(-x,p,s); add(x,r,q)
        self.info=(R,N,G,E,group,L,Y,pl,ow,side,above)
    def verify(self,model):
        pos=set(model); bit=lambda x:x in pos
        R,N,G,E,g,L,Y,pl,ow,side,above=self.info
        def sign(x): return 1 if bit(x) else -1
        def bracket(i,j,k):
            # Projective normals (slope, intercept, 1); p=(0,1,0).
            # All three finite: put a like-colored pair first cyclically.
            if k==N: return 0 if g[i]==g[j] else sign(L[g[i],g[j]])
            for i,j,k in ((i,j,k),(j,k,i),(k,i,j)):
                if (i<R)==(j<R): break
            if g[i]==g[j]:
                return 0 if g[k]==g[i] else -sign(Y[i,j])*sign(L[g[i],g[k]])
            e=pl[i,j]
            if (i<R)==(k<R):
                if k in E[e]: return 0
                t=above(e,i,k)
            else:
                if bit(ow[e,k]): return 0
                t=side[e,k]
            return sign(L[g[i],g[j]])*sign(t)
        chi={}
        for a,b,c in C(range(N+1),3):
            s=bracket(a,b,c)
            for i,j,k in permutations((a,b,c)):
                par=(int(i>j)+int(i>k)+int(j>k))&1
                chi[i,j,k]=(-s if par else s)
        bad=0
        for i in range(N+1):
            for a,b,c,d in C([q for q in range(N+1) if q!=i],4):
                t=(chi[i,a,b]*chi[i,c,d],-chi[i,a,c]*chi[i,b,d],chi[i,a,d]*chi[i,b,c])
                bad+=(max(t)>0)!=(min(t)<0)
        code=''.join('0' if not chi[t] else '+' if chi[t]>0 else '-' for t in C(range(N+1),3))
        return bad,[(e,k) for (e,k),v in ow.items() if bit(v)],code

def run(S,Z,sec,unsafe=True,solver="cadical195"):
    F=Model(S,Z,unsafe)
    # Conflict-bounded CaDiCaL has no asynchronous interrupt support.
    # All timed solves use interruptible Glucose; avoid timeout-as-UNSAT.
    if solver=="cadical195":
        with Solver(name=solver,bootstrap_with=F.f) as sol:
            sol.conf_budget(sec)
            ans=sol.solve_limited()
            return ans,(F.verify(sol.get_model()) if ans else sol.accum_stats()["conflicts"])
    with Solver(name=solver,bootstrap_with=F.f) as sol:
        clock=Timer(sec,sol.interrupt); clock.start()
        try: ans=sol.solve_limited(expect_interrupt=True)
        finally: clock.cancel(); clock.join()
        return ans,(F.verify(sol.get_model()) if ans else sol.accum_stats()["conflicts"])

def det(a,b,c):
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def from_coords(p,P):
    G={sum(1<<k for k,x in enumerate(P) if not det(p,y,x)) for y in P}
    A={sum(1<<k for k,x in enumerate(P) if not det(y,z,x)) for y,z in C(P,2) if det(p,y,z)}
    return tuple(sorted(G)),tuple(sorted(A))
p=(1,0,0)
S=from_coords(p,[(-1,0,1),(1,0,1),(0,-1,1),(0,0,1),(0,1,1)])
Z=from_coords(p,[(0,1,0),(-1,-2,1),(-1,2,1),(1,-2,1),(1,2,1)])
ans,info=run(S,Z,5000,False)
assert ans and info[0]==0, (ans,info)
print("Actual (1,5,5) coordinate control SAT; all GP relations verified.",flush=True)

start=monotonic(); outcomes=Counter(); unresolved=[]; data={}; queue=[]
for h,s in shards:
    d,pp=parse(h,s); data.update(d); queue.extend(pp)
for a,b in queue:
    if monotonic()-start>235:
        unresolved.append((a,b)); outcomes["untried"]+=1; continue
    ans,info=run(data[a],data[b],8000)
    if ans:
        print("Sweep-SAT",a,b,"failed GP relations",info[0],"owners",info[1],flush=True)
        if not info[0]: print("Verified chirotope (not real coordinates):",data[a],data[b],info[2],flush=True)
    tag="UNSAT" if ans is False else "SAT" if ans else "UNKNOWN"
    outcomes[tag]+=1
    if ans is not False: unresolved.append((a,b))
    if sum(outcomes.values())%20==0: print("Prefix",sum(outcomes.values()),dict(outcomes),flush=True)
print("Event-chronology outcomes",dict(outcomes),"of",len(queue))
print("Explicit exclusions:",[t for t in queue if t not in unresolved])
print("Still outstanding:",unresolved,"elapsed",round(monotonic()-start,1))
```
