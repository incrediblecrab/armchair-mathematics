```python
from itertools import combinations
from collections import defaultdict, Counter
from functools import lru_cache
from threading import Timer
from hashlib import sha256
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

N = 28
V = range(N)
pairs = list(combinations(V, 2))

def ap(rows):
    n = len(rows)
    R = [1]*n
    for i in range(n-2,-1,-1):
        L = 1
        z = rows[i] >> (i+1)
        while z:
            bit = z & -z
            j = i + bit.bit_length()
            old = L
            L = max(L, 1+R[j])
            if L >= 6: return True
            R[j] = max(R[j], 1+old)
            z -= bit
    return False

def rows_for(w, cut):
    n = len(w)
    order = [*range(cut,n), *range(cut)]
    return [sum(1<<j for j,y in enumerate(order)
                if (x<y and w[x]>=w[y]) or (y<x and w[y]>=w[x]))
            for x in order]

# Prefix tries for each two-rank projection, with 2 marking the linear cut.
prefix = {()}
for ones in combinations(range(10),5):
    w = tuple(int(i in ones) for i in range(10))
    if any(2*sum(w[:i])>i for i in range(11)): continue
    for c in range(11):
        if not ap(rows_for(w,c)):
            s = w[:c]+(2,)+w[c:]
            prefix.update(s[:j] for j in range(1,12))
P = list(combinations(range(4),2))
def words(w=(), counts=(0,0,0,0), projs=((),)*6, cut=None):
    if len(w)==20 and cut is not None:
        yield w,cut
        return
    for a in range(5):
        if a==4 and cut is not None: continue
        if a<4 and (counts[a]==5 or (a and counts[a]==counts[a-1])): continue
        p = tuple(z+((2 if a==4 else int(a==y)),) if a in (4,x,y) else z
                  for z,(x,y) in zip(projs,P))
        if not all(z in prefix for z in p): continue
        if a==4: yield from words(w,counts,p,len(w))
        else:
            c=list(counts); c[a]+=1
            yield from words(w+(a,),tuple(c),p,cut)

# Inserting a blue neighbour forces an entire arc of the anchor's red
# neighbours to see it in blue. Keep the two orientations separate.
start=monotonic()
patterns=defaultdict(set)
orientation=defaultdict(set)
cuts=singles=0
for w,c in words():
    b=rows_for(w,c)
    if sum(max(0,z.bit_count()-7) for z in b)>8 or ap(b): continue
    cuts+=1
    p=20-c
    lo=(1<<p)-1
    base=[(z&lo)|((z&~lo)<<1) for z in b]
    base.insert(p,0)
    slots=[]
    for t in range(22):
        low=(1<<t)-1
        v=p+(t<=p)
        tmp=[(z&low)|((z&~low)<<1) for z in base]
        tmp.insert(t,0)
        interior=sum(1<<j for j in range(min(v,t)+1,max(v,t)))
        exterior=((1<<22)-1)^interior^(1<<v)^(1<<t)
        ok=False
        for direction,side in enumerate((interior,exterior)):
            a=tmp.copy()
            z=side|(1<<v)
            a[t]=z
            while z:
                bit=z&-z; a[bit.bit_length()-1]|=1<<t; z-=bit
            if sum(max(0,z.bit_count()-7) for z in a)>8 or ap(a): continue
            ok=True
            singles+=1
            # Reinsert six other blue neighbours anywhere, in the three
            # regions separated by v and t. Neither rotate nor reflect AP.
            for left in range(7):
                for mid in range(7-left):
                    u=v+left+(mid if v>t else 0)
                    x=t+left+(mid if t>v else 0)
                    orientation[u,x].add(direction)
        if ok: slots.append(t)
    patterns[p].add(tuple(slots))
assert cuts==2170
maximal={}
for p,S in patterns.items():
    maximal[p]=[s for s in sorted(S,key=lambda a:(-len(a),a))
                if not any(set(s)<set(t) for t in S)]
print("anchor cuts",cuts,"single insertions incl orientation",singles,
      "slot signatures",sum(map(len,patterns.values())),
      "maximal",sum(map(len,maximal.values())),flush=True)
print("maximal slot signatures by base anchor index",
      {p:len(s) for p,s in sorted(maximal.items())},flush=True)
print("tight blue directed pairs",len(orientation),
      "two orientations",sum(len(s)==2 for s in orientation.values()),
      "max cyclic distance",max(min(abs(u-x),28-abs(u-x)) for u,x in orientation),flush=True)

# Project the seven insertions onto the full blue-neighbour mask of every
# tight vertex. This is a relaxation: different inserted neighbours have
# not yet been tested together. Use the exact full-graph DP below.
masks=[set() for _ in V]
def insert(slots,p,j=0,left=7,mask=0,before=0):
    if left==0:
        masks[p+before].add(mask)
        return
    if j==len(slots): return
    t=slots[j]
    for k in range(left+1):
        insert(slots,p,j+1,left-k,
               mask|(((1<<k)-1)<<(t+7-left)),before+k*(t<=p))
for p,S in maximal.items():
    for s in S: insert(s,p)
print("possible tight-neighbour masks by vertex",list(map(len,masks)),
      "projection time",round(monotonic()-start,2),flush=True)

class Form:
    def __init__(self): self.n=1; self.f=[[1]]
    def var(self): self.n+=1; return self.n
    def add(self,*xs):
        if 1 in xs:return
        c=list(dict.fromkeys(x for x in xs if x!=-1))
        if not any(-x in c for x in c):self.f.append(c)
    def either(self,a,b):
        if a==1 or b==1 or a==-b:return 1
        if a==-1 or a==b:return b
        if b==-1:return a
        z=self.var()
        self.add(-a,z);self.add(-b,z);self.add(a,b,-z)
        return z
    def both(self,a,b):return -self.either(-a,-b)
    def am(self,x,k):
        x=list(x)
        if len(x)<=k:return
        if k==0:
            for a in x:self.add(-a)
        else:
            z=CardEnc.atmost(x,k,top_id=self.n,encoding=EncType.seqcounter)
            self.n=max(z.nv,self.n);self.f.extend(z.clauses)
    def thresholds(self,x,k):
        r=[1]+[-1]*k
        for a in x:
            r=[1]+[self.either(r[j],self.both(a,r[j-1])) for j in range(1,k+1)]
        return r

def build(m):
    C=Form()
    add,new=C.add,C.var
    e={p:new() for p in pairs}
    def B(i,j):return e[min(i,j),max(i,j)] if i!=j else -1
    H=[];excess=2*(m-98);ex=[]
    for v in V:
        row=C.thresholds([B(v,x) for x in V if x!=v],8+excess)
        add(row[7]);add(-row[-1]);H.append(row[8]);ex.extend(row[8:-1])
    C.am(ex,excess)
    # Reduced, per-row decision diagrams for projected anchor masks.
    for v in V:
        order=sorted((x for x in V if x!=v),
                     key=lambda x:(min((x-v)%N,(v-x)%N),x))
        nodes={}
        def bdd(i,ms):
            if not ms:return -1
            if i==len(order):return 1
            x=order[i];bit=1<<x
            lo=bdd(i+1,[s for s in ms if not s&bit])
            hi=bdd(i+1,[s for s in ms if s&bit])
            if lo==hi:return lo
            key=(i,lo,hi)
            if key not in nodes:
                z=nodes[key]=new()
                add(-z,B(v,x),lo);add(-z,-B(v,x),hi)
            return nodes[key]
        add(H[v],bdd(0,masks[v]))
    # Left-start AP6 interval DP (forward implications suffice).
    LL={};RR={}
    for i in V:LL[i,i]=RR[i,i]=[1,1]+[-1]*5
    for d in range(1,N):
        for i in range(N-d):
            j=i+d
            for A,D,P,Q,K in ((LL,RR,(i,j-1),(i+1,j),6),
                              (RR,LL,(i+1,j),(i,j-1),5)):
                z=[1,1]+[new() if s<=d+1 else -1 for s in range(2,K+1)]
                A[i,j]=z
                for s in range(2,K+1):
                    add(-A[P][s],z[s])
                    add(-B(i,j),-D[Q][s-1],z[s])
            add(-LL[i,j][6])
    alive=e.copy();missing=[]
    for t in range(4):
        nxt={}
        for v in V:
            line=([(x,v) for x in range(v)] if not t%2 else
                  [(v,x) for x in range(N-1,v,-1)])
            seen=-1
            for p in line:
                nxt[p]=C.both(alive[p],seen);seen=C.either(seen,alive[p])
            if seen!=-1:missing.append(-seen)
        alive=nxt
    assert len(missing)==102
    for z in alive.values():add(-z)
    C.am(missing,102-m)
    arc=lambda u,v:[(u+t)%28 for t in range(1,(v-u)%28)]
    p2={(u,v):new() for u in V for v in V if u!=v}
    p3={p:new() for p in p2}
    for u,v in p2:
        for x in arc(u,v):
            add(B(u,x),B(x,v),p2[u,v])
            add(-p2[u,x],B(x,v),p3[u,v])
        dirs=orientation.get((u,v),set())
        if not dirs:add(H[u],-B(u,v))
        elif len(dirs)==1:
            a,b=sorted((u,v))
            if dirs=={1}:a,b=b,a
            add(H[u],-B(u,v),-p2[a,b])
        else:add(H[u],-B(u,v),-p2[u,v],-p2[v,u])
    for u,v in pairs:add(-p3[u,v],-p3[v,u])

    # The first three greedy mutually red tight anchors. Bound the total
    # height of the common-red-neighbour posets in their three gaps.
    prefs=[];near=[]
    for r in range(3):
        a=[new() for _ in V];pref=[];last=-1;nb=[new() for _ in V]
        for x in V:
            add(-last,-a[x]);last=C.either(last,a[x]);pref.append(last)
            required=[-H[x]]+[-z[x] for z in near]
            if r:required.append(prefs[-1][x-1] if x else -1)
            for z in required:add(-a[x],z)
            add(*[-z for z in required],last)
            for y in V:
                add(-a[x],-nb[y],B(x,y));add(-a[x],nb[y],-B(x,y))
        add(last);prefs.append(pref);near.append(nb)
    ht=[]
    for r in range(3):
        s=(r+1)%3;h,k=new(),new();ht.extend((h,k));add(-k,h)
        stream=([(x,C.both(prefs[r][x-1] if x else -1,-prefs[s][x])) for x in V] if r<2
                else [(x,prefs[2][x-1] if x else -1) for x in V]+[(x,-prefs[0][x]) for x in V])
        entries=[]
        for x,inside in stream:
            c=C.both(inside,C.both(-near[r][x],-near[s][x]));q=new()
            add(-c,h);add(-q,k)
            for y,d,t in entries:
                if x!=y:
                    add(-c,-d,B(x,y),-t);add(-c,-d,B(x,y),q)
            entries.append((x,c,q))
    C.am(ht,2)
    return C,e

def verify(C,proof):
    n=0
    with Solver(name='m22',bootstrap_with=C.f) as T:
        for raw in proof:
            if raw.startswith('d'):continue
            c=list(map(int,raw.split()));assert c.pop()==0
            ok,_=T.propagate(assumptions=[-x for x in c])
            assert not ok,(n,c)
            T.add_clause(c);n+=1
            if not c:return n
        assert not T.propagate()[0]
    return n

for m in range(102,97,-1):
    if monotonic()-start>233:break
    C,e=build(m)
    print("instance",m,C.n,len(C.f),flush=True)
    with Solver(name='g4',bootstrap_with=C.f,with_proof=True) as S:
        alarm=Timer(26,S.interrupt);alarm.start()
        try:ans=S.solve_limited(expect_interrupt=True)
        finally:alarm.cancel();alarm.join()
        print(m,ans,S.accum_stats(),flush=True)
        if ans is False:
            pr=S.get_proof() or []
            print("checked",m,verify(C,pr),"RUP additions; proof SHA256",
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
