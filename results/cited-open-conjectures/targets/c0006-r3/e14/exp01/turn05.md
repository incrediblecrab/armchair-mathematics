```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from hashlib import sha256
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start=monotonic()
N=28
V=range(N)
pairs=list(combinations(V,2))

def ap(rows):
    R=[1]*len(rows)
    for i in range(len(rows)-2,-1,-1):
        L=1
        z=rows[i]>>(i+1)
        while z:
            bit=z&-z
            j=i+bit.bit_length()
            L,R[j]=max(L,1+R[j]),max(R[j],1+L)
            if L>=6:return True
            z-=bit
    return False

def rows(w,c):
    o=[*range(c,len(w)),*range(c)]
    return [sum(1<<j for j,y in enumerate(o)
                if (x<y and w[x]>=w[y]) or (y<x and w[y]>=w[x])) for x in o]

prefix={()}
for ones in combinations(range(10),5):
    w=tuple(int(i in ones) for i in range(10))
    if any(2*sum(w[:i])>i for i in range(11)):continue
    for c in range(11):
        if not ap(rows(w,c)):
            s=w[:c]+(2,)+w[c:]
            prefix.update(s[:i] for i in range(1,12))
P=list(combinations(range(4),2))
def words(w=(),cnt=(0,)*4,proj=((),)*6,c=None):
    if len(w)==20 and c is not None:
        yield w,c
        return
    for a in range(5):
        if a==4 and c is not None:continue
        if a<4 and (cnt[a]==5 or (a and cnt[a]==cnt[a-1])):continue
        pp=tuple(z+((2 if a==4 else int(a==y)),) if a in (4,x,y) else z
                 for z,(x,y) in zip(proj,P))
        if not all(z in prefix for z in pp):continue
        if a==4:yield from words(w,cnt,pp,len(w))
        else:
            ct=list(cnt);ct[a]+=1
            yield from words(w+(a,),tuple(ct),pp,c)

# Fixed-length decision diagram, symbols 0..3 = clockwise red-neighbour
# rank minus one, 4 = blue neighbour, 5 = anchor itself.
Z=(0,)*6
nodes=[Z,Z]
intern={}
def mk(ch):
    if ch==Z:return 0
    z=intern.get(ch)
    if z is None:
        z=len(nodes);intern[ch]=z;nodes.append(ch)
    return z
@lru_cache(None)
def union(a,b):
    if a==b or not b:return a
    if not a:return b
    return mk(tuple(union(x,y) for x,y in zip(nodes[a],nodes[b])))
def merge(rr):
    while len(rr)>1:
        rr=[union(rr[i],rr[i+1]) if i+1<len(rr) else rr[i] for i in range(0,len(rr),2)]
    return rr[0]

roots=[]
direction={}
cuts=single=0
for w,c in words():
    b=rows(w,c)
    if sum(max(0,z.bit_count()-7) for z in b)>8 or ap(b):continue
    cuts+=1
    p=20-c
    lo=(1<<p)-1
    base=[(z&lo)|((z&~lo)<<1) for z in b];base.insert(p,0)
    slots=set()
    for t in range(22):
        low=(1<<t)-1
        v=p+(t<=p)
        tmp=[(z&low)|((z&~low)<<1) for z in base];tmp.insert(t,0)
        interior=sum(1<<j for j in range(min(v,t)+1,max(v,t)))
        exterior=((1<<22)-1)^interior^(1<<v)^(1<<t)
        for side,s in enumerate((interior,exterior)):
            a=tmp.copy();z=s|(1<<v);a[t]=z
            while z:
                bit=z&-z;a[bit.bit_length()-1]|=1<<t;z-=bit
            if sum(max(0,z.bit_count()-7) for z in a)>8 or ap(a):continue
            slots.add(t);single+=1
            for l in range(7):
                for mid in range(7-l):
                    u=v+l+mid*(v>t);x=t+l+mid*(t>v)
                    direction[u,x]=direction.get((u,x),0)|(1<<side)
    seq=w[c:]+(5,)+w[:c]
    @lru_cache(None)
    def diag(i,k):
        if i==21 and k==0:return 1
        ch=[0]*6
        if i<21:ch[seq[i]]=diag(i+1,k)
        if i in slots and k:ch[4]=diag(i,k-1)
        return mk(tuple(ch))
    roots.append(diag(0,7));diag.cache_clear()
assert (cuts,single)==(2170,13675)
root=merge(roots)
union.cache_clear()

# Specialize the common diagram to each fixed physical anchor position.
layers=[]
for v in V:
    @lru_cache(None)
    def restrict(z,i):
        if z<2:return z
        return mk(tuple(restrict(ch,i+1) if (s==5)==(i==v) else 0
                        for s,ch in enumerate(nodes[z])))
    rt=restrict(root,0);restrict.cache_clear()
    lay=[{rt}]
    for i in V:
        lay.append({ch for z in lay[-1] for ch in nodes[z] if ch})
    assert lay[-1]=={1}
    layers.append(lay)
print("cuts/single insertions",cuts,single,"specialized diagram nodes",
      [sum(map(len,L[:-1])) for L in layers],"seconds",round(monotonic()-start,2),flush=True)

class Form:
    def __init__(self):self.n=1;self.f=[[1]]
    def var(self):self.n+=1;return self.n
    def add(self,*xs):
        if 1 in xs:return
        c=list(dict.fromkeys(x for x in xs if x!=-1))
        if not any(-x in c for x in c):self.f.append(c)
    def either(self,a,b):
        if a==1 or b==1 or a==-b:return 1
        if a==-1 or a==b:return b
        if b==-1:return a
        z=self.var();self.add(-a,z);self.add(-b,z);self.add(a,b,-z);return z
    def both(self,a,b):return -self.either(-a,-b)
    def am(self,x,k):
        x=list(x)
        if len(x)<=k:return
        if k==0:
            for a in x:self.add(-a)
        else:
            e=CardEnc.atmost(x,k,top_id=self.n,encoding=EncType.seqcounter)
            self.f.extend(e.clauses);self.n=max(e.nv,self.n)

def build(m):
    C=Form();new,add=C.var,C.add
    e={p:new() for p in pairs}
    B=lambda a,b:e[min(a,b),max(a,b)] if a!=b else -1
    H=[new() for v in V];E=2*(m-98)
    C.am(H,E)
    for v in V:
        zs=[B(v,x) for x in V if x!=v]
        # At high vertices require degree >=8; tight rows get exactly
        # seven directly from the diagram.
        cc=CardEnc.atleast(zs,8,top_id=C.n,encoding=EncType.seqcounter)
        C.n=cc.nv
        for cl in cc.clauses:add(-H[v],*cl)

    # d(u,v) is the maximum length of a red clockwise u-v path with
    # a red triangulation on the arc side (only defined on red uv).
    # All lengths 1..d are attainable by successively removing ears
    # other than u,v, or by the recursive split at a red triangle.
    # Hence d(u,v)+d(v,u)<=5. At a tight endpoint u, both sets
    # {d(u,v)} and {d(v,u)} split its 20 red neighbours into four
    # blue cliques (each has size 5). Thus equality holds termwise;
    # the outgoing d's also equal the ordinary clockwise path ranks.
    D={};sym={}
    for u in V:
        for v in V:
            if u==v:continue
            t=[1,-B(u,v),new(),new(),new(),-1]
            D[u,v]=t
            for k in (2,3,4):add(-t[k],t[k-1])
            sym[u,v]=[C.both(t[k],-t[k+1]) for k in range(1,5)]+[B(u,v),-1]
    for u,v in pairs:
        a,b=D[u,v],D[v,u]
        for j in (2,3,4):add(-a[j],-b[6-j])
        for j in range(2,5):
            for h in (H[u],H[v]):add(h,B(u,v),a[j],b[6-j-1])
    for u,v,w in combinations(V,3):
        for a,b,c in ((u,v,w),(v,w,u),(w,u,v)):
            x,y,z=D[a,b],D[b,c],D[a,c]
            for i in range(1,5):
                for j in range(1,6-i):
                    add(B(a,c),-x[i],-y[j],z[i+j])
        # Every red triangle, hence in particular the existential
        # anchor triangle, has total arc budget <=5. A gap path of
        # h common red neighbours triangulates a path of length h+1.
        for i in range(1,5):
            for j in range(1,6-i):
                k=6-i-j
                add(-D[u,v][i],-D[v,w][j],-D[w,u][k])

    for v,L in enumerate(layers):
        nxt={1:1,0:-1}
        for i in reversed(V):
            S=sym[v,i] if i!=v else [-1]*5+[1]
            cur={0:-1}
            support=set()
            for z in sorted(L[i]):
                ch=nodes[z];valid=[s for s,q in enumerate(ch) if q]
                support.update(valid)
                if i==v:
                    cur[z]=nxt[ch[5]];continue
                if len(valid)==1:
                    s=valid[0];cur[z]=C.both(S[s],nxt[ch[s]])
                    continue
                q=cur[z]=new()
                add(-q,*(S[s] for s in valid))
                for s in valid:add(-q,-S[s],nxt[ch[s]])
            add(H[v],*(S[s] for s in sorted(support)))
            for s in set(range(5))-support:add(H[v],-S[s])
            nxt=cur
        add(H[v],nxt[next(iter(L[0]))])

    LL={};RR={}
    for i in V:LL[i,i]=RR[i,i]=[1,1]+[-1]*5
    for d in range(1,N):
        for i in range(N-d):
            j=i+d
            for A,F,p,q,K in ((LL,RR,(i,j-1),(i+1,j),6),
                              (RR,LL,(i+1,j),(i,j-1),5)):
                z=[1,1]+[new() if s<=d+1 else -1 for s in range(2,K+1)]
                A[i,j]=z
                for s in range(2,K+1):
                    add(-A[p][s],z[s]);add(-B(i,j),-F[q][s-1],z[s])
            add(-LL[i,j][6])
    alive=e.copy();miss=[]
    for t in range(4):
        nxt={}
        for v in V:
            line=([(x,v) for x in range(v)] if not t%2 else
                  [(v,x) for x in range(N-1,v,-1)])
            seen=-1
            for p in line:
                nxt[p]=C.both(alive[p],seen);seen=C.either(seen,alive[p])
            if seen!=-1:miss.append(-seen)
        alive=nxt
    assert len(miss)==102
    for z in alive.values():add(-z)
    C.am(miss,102-m)
    if 102-m:
        cc=CardEnc.atleast(miss,102-m,top_id=C.n,encoding=EncType.seqcounter)
        C.n=cc.nv;C.f.extend(cc.clauses)
    p2={(u,v):new() for u in V for v in V if u!=v}
    p3={p:new() for p in p2}
    for u,v in p2:
        for t in range(1,(v-u)%N):
            x=(u+t)%N
            add(B(u,x),B(x,v),p2[u,v]);add(-p2[u,x],B(x,v),p3[u,v])
        dirs=direction.get((u,v),0)
        if not dirs:add(H[u],-B(u,v))
        elif dirs in (1,2):
            a,b=sorted((u,v))
            if dirs==2:a,b=b,a
            add(H[u],-B(u,v),-p2[a,b])
        else:add(H[u],-B(u,v),-p2[u,v],-p2[v,u])
        # A triangulated arc of length at least 3 is a 3-edge path.
        add(-D[u,v][3],p3[u,v])
    for u,v in pairs:add(-p3[u,v],-p3[v,u])

    # Existential, greedily chosen mutually red tight anchor positions.
    near=[];lastpref=None
    for r in range(3):
        aa=[new() for _ in V];nb=[new() for _ in V];pref=[];last=-1
        for x in V:
            add(-last,-aa[x]);last=C.either(last,aa[x]);pref.append(last)
            req=[-H[x]]+[-b[x] for b in near]
            if r:req.append(lastpref[x-1] if x else -1)
            for z in req:add(-aa[x],z)
            add(*[-z for z in req],last)
            for y in V:
                add(-aa[x],-nb[y],B(x,y));add(-aa[x],nb[y],-B(x,y))
        add(last);near.append(nb);lastpref=pref
    return C,e

def verify(C,pr):
    n=0
    with Solver(name='m22',bootstrap_with=C.f) as T:
        for raw in pr:
            if raw.startswith('d'):continue
            c=list(map(int,raw.split()));assert c.pop()==0
            ok,_=T.propagate(assumptions=[-x for x in c])
            assert not ok,(n,c)
            T.add_clause(c);n+=1
            if not c:return n
        assert not T.propagate()[0]
    return n

for m in range(102,97,-1):
    if monotonic()-start>232:break
    C,e=build(m)
    print("instance",m,C.n,len(C.f),flush=True)
    with Solver(name='g4',bootstrap_with=C.f,with_proof=True) as S:
        alarm=Timer(30,S.interrupt);alarm.start()
        try:ans=S.solve_limited(expect_interrupt=True)
        finally:alarm.cancel();alarm.join()
        print(m,ans,S.accum_stats(),flush=True)
        if ans is False:
            pr=S.get_proof() or []
            print("checked",m,verify(C,pr),"RUP additions; SHA256",
                  sha256(('\n'.join(pr)+'\n').encode()).hexdigest(),flush=True)
        elif ans:
            model=set(S.get_model());blue={p for p,x in e.items() if x in model}
            rc=bc=0
            for a,b,c,d,f,g in combinations(V,6):
                rc+=all(p not in blue for p in ((a,b),(b,c),(c,d),(d,f),(f,g),(a,g)))
                bc+=all(p in blue for p in ((a,g),(b,g),(b,f),(c,f),(c,d)))
            print("zero-based blue edges",sorted(blue),"red MC6, blue AP6",rc,bc,flush=True)
            assert len(blue)==m and (rc,bc)==(0,0)
            break
```
