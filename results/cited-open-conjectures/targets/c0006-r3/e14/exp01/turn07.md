```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from hashlib import sha256
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = monotonic()
N = 28
V = range(N)
pairs = list(combinations(V, 2))

def ap(b):
    r = [1]*len(b)
    for i in range(len(b)-2, -1, -1):
        l = 1
        z = b[i] >> (i+1)
        while z:
            bit = z & -z
            j = i + bit.bit_length()
            l, r[j] = max(l, 1+r[j]), max(r[j], 1+l)
            if l >= 6: return True
            z -= bit
    return False

def rows(w,c):
    o = [*range(c,len(w)), *range(c)]
    return [sum(1<<j for j,y in enumerate(o)
                if (x<y and w[x]>=w[y]) or (y<x and w[y]>=w[x])) for x in o]

prefix = {()}
for ones in combinations(range(10),5):
    w = tuple(int(i in ones) for i in range(10))
    if any(2*sum(w[:i])>i for i in range(11)): continue
    for c in range(11):
        if not ap(rows(w,c)):
            s = w[:c]+(2,)+w[c:]
            prefix.update(s[:i] for i in range(1,12))
P = list(combinations(range(4),2))
def words(w=(),cnt=(0,)*4,proj=((),)*6,c=None):
    if len(w)==20 and c is not None:
        yield w,c
        return
    for a in range(5):
        if a==4 and c is not None: continue
        if a<4 and (cnt[a]==5 or (a and cnt[a]==cnt[a-1])): continue
        pp = tuple(z+((2 if a==4 else int(a==y)),) if a in (4,x,y) else z
                   for z,(x,y) in zip(proj,P))
        if not all(z in prefix for z in pp): continue
        if a==4: yield from words(w,cnt,pp,len(w))
        else:
            ct=list(cnt); ct[a]+=1
            yield from words(w+(a,),tuple(ct),pp,c)

Z = (0,)*6
nodes = [Z,Z]
intern = {}
def mk(ch):
    if ch==Z: return 0
    z=intern.get(ch)
    if z is None:
        z=len(nodes); intern[ch]=z; nodes.append(ch)
    return z

@lru_cache(None)
def union(a,b):
    if a==b or not b: return a
    if not a: return b
    return mk(tuple(union(x,y) for x,y in zip(nodes[a],nodes[b])))

roots=[]
direction={}
single=0
for w,c in words():
    b=rows(w,c)
    if sum(max(0,z.bit_count()-7) for z in b)>8 or ap(b): continue
    p=20-c; lo=(1<<p)-1
    base=[(z&lo)|((z&~lo)<<1) for z in b]; base.insert(p,0)
    slots=set()
    for t in range(22):
        low=(1<<t)-1; v=p+(t<=p)
        tmp=[(z&low)|((z&~low)<<1) for z in base]; tmp.insert(t,0)
        inside=(1<<max(v,t))-(1<<(min(v,t)+1))
        outside=((1<<22)-1)^inside^(1<<v)^(1<<t)
        for side,s in enumerate((inside,outside)):
            a=tmp.copy(); z=s|(1<<v); a[t]=z
            while z:
                bit=z&-z; a[bit.bit_length()-1]|=1<<t; z-=bit
            if sum(max(0,z.bit_count()-7) for z in a)>8 or ap(a): continue
            slots.add(t); single+=1
            for l in range(7):
                for mid in range(7-l):
                    u=v+l+mid*(v>t); x=t+l+mid*(t>v)
                    direction[u,x]=direction.get((u,x),0)|(1<<side)
    seq=w[c:]+(5,)+w[:c]
    @lru_cache(None)
    def diag(i,k):
        if i==21 and not k: return 1
        ch=[0]*6
        if i<21: ch[seq[i]]=diag(i+1,k)
        if i in slots and k: ch[4]=diag(i,k-1)
        return mk(tuple(ch))
    roots.append(diag(0,7)); diag.cache_clear()
assert len(roots)==2170 and single==13675 and len(direction)==529
while len(roots)>1:
    roots=[union(roots[i],roots[i+1]) if i+1<len(roots) else roots[i]
           for i in range(0,len(roots),2)]
union.cache_clear()
layers=[]
for v in V:
    @lru_cache(None)
    def restrict(z,i):
        if z<2: return z
        return mk(tuple(restrict(ch,i+1) if (s==5)==(i==v) else 0
                        for s,ch in enumerate(nodes[z])))
    rt=restrict(roots[0],0); restrict.cache_clear()
    L=[{rt}]
    for i in V: L.append({ch for z in L[-1] for ch in nodes[z] if ch})
    assert L[-1]=={1}
    layers.append(L)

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
        z=self.var();self.add(-a,z);self.add(-b,z);self.add(a,b,-z);return z
    def both(self,a,b):return -self.either(-a,-b)
    def card(self,x,k,atleast=False,guard=1):
        x=list(x)
        if not atleast and k>=len(x):return
        if not atleast and k==0:
            for a in x:self.add(-guard,-a)
        elif atleast and k==1:self.add(-guard,*x)
        else:
            op=CardEnc.atleast if atleast else CardEnc.atmost
            cc=op(x,k,top_id=self.n,encoding=EncType.seqcounter)
            self.n=max(self.n,cc.nv)
            for cl in cc.clauses:self.add(-guard,*cl)

def build(m):
    C=Form(); new,add=C.var,C.add
    e={p:new() for p in pairs}
    B=lambda a,b:e[min(a,b),max(a,b)] if a!=b else -1
    H=[new() for v in V]
    C.card(H,2*m-196)
    for v in V:C.card([B(v,x) for x in V if x!=v],8,True,H[v])

    # The next outer peel removes first row in each column, then last
    # column in each row. The next INNER peel removes first column in
    # each row, then last row in each column. Any interleaving is valid:
    # undo it backwards, extending at the designated end of the path.
    # After o outer and h inner peels the possible cells satisfy
    # i>=ceil(o/2), j<=27-floor(o/2), j-i>=1+h. Thus the next peel
    # has exactly 27-o-h potential lines. At depth three the two ends
    # use the same lines; those lines can contain at most one survivor.
    chains=0
    def peel(cells,o,h,holes):
        nonlocal chains
        depth=o+h
        for outer in ((True,) if depth==3 else (True,False)):
            col=(o%2==0) if outer else (h%2==1)
            rev=(not col) if outer else col
            groups={}
            for p,z in cells.items():
                groups.setdefault(p[1 if col else 0],[]).append((p,z))
            assert len(groups)==27-depth
            more=[]; nxt={}
            for line in groups.values():
                seen=-1
                for p,z in sorted(line,reverse=rev):
                    if seen!=-1:
                        if depth==3:add(-z,-seen)
                        else:nxt[p]=C.both(z,seen)
                    seen=C.either(seen,z)
                if m==102:
                    add(*(z for p,z in line))
                else:more.append(-seen)
            if depth==3:
                chains+=1
                if m!=102:
                    allholes=holes+more
                    assert len(allholes)==102
                    C.card(allholes,102-m)
                    C.card(allholes,102-m,True)
            else:peel(nxt,o+int(outer),h+int(not outer),holes+more)
    peel(e,0,0,[])
    assert chains==8

    D={};sym={}
    for u in V:
        for v in V:
            if u==v:continue
            t=[1,-B(u,v),new(),new(),new(),-1];D[u,v]=t
            for k in (2,3,4):add(-t[k],t[k-1])
            sym[u,v]=[C.both(t[k],-t[k+1]) for k in range(1,5)]+[B(u,v),-1]
    for u,v in pairs:
        a,b=D[u,v],D[v,u]
        for j in (2,3,4):
            add(-a[j],-b[6-j])
            # If one end is tight, both clockwise depth lists have
            # five of each depth. Their sums force d(u,v)+d(v,u)=5.
            for hi in (H[u],H[v]):add(hi,B(u,v),a[j],b[6-j])
    for u,v,w in combinations(V,3):
        for a,b,c in ((u,v,w),(v,w,u),(w,u,v)):
            x,y,z=D[a,b],D[b,c],D[a,c]
            for i in range(1,5):
                for j in range(1,6-i):add(B(a,c),-x[i],-y[j],z[i+j])
        for i in range(1,5):
            for j in range(1,6-i):add(-D[u,v][i],-D[v,w][j],-D[w,u][6-i-j])

    for v,L in enumerate(layers):
        symbols=[sym[v,i] if i!=v else [-1]*5+[1] for i in V]
        nxt={1:1,0:-1}
        for i in reversed(V):
            S=symbols[i];cur={0:-1};support=set()
            for z in sorted(L[i]):
                ch=nodes[z];valid=[s for s,q in enumerate(ch) if q]
                support.update(valid)
                if i==v:cur[z]=nxt[ch[5]];continue
                if len(valid)==1:
                    s=valid[0];cur[z]=C.both(S[s],nxt[ch[s]]);continue
                q=cur[z]=new()
                add(-q,*(S[s] for s in valid))
                for s in valid:add(-q,-S[s],nxt[ch[s]])
            add(H[v],*(S[s] for s in sorted(support)))
            for s in set(range(5))-support:add(H[v],-S[s])
            nxt=cur
        add(H[v],nxt[next(iter(L[0]))])

        # Binary projections of the same accepted words. If a red arc
        # depth is selected, propagate its allowed depths at every other
        # red neighbour without waiting for a full diagram path.
        for i in V:
            if i==v:continue
            for s in range(5):
                reach={nodes[z][s] for z in L[i]}-{0}
                if not reach:continue
                for j in range(i+1,N):
                    allowed={k for k in range(6) if any(nodes[z][k] for z in reach)}
                    if j!=v:
                        global_support={k for k in range(5) if any(nodes[z][k] for z in L[j])}
                        if allowed!=global_support:
                            add(H[v],-symbols[i][s],*(symbols[j][k] for k in sorted(allowed)))
                            for k in global_support-allowed:add(H[v],-symbols[i][s],-symbols[j][k])
                    reach={q for z in reach for q in nodes[z] if q}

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
    p2={(u,v):new() for u in V for v in V if u!=v}
    p3={p:new() for p in p2}
    for u,v in p2:
        for t in range(1,(v-u)%N):
            x=(u+t)%N
            add(B(u,x),B(x,v),p2[u,v]);add(-p2[u,x],B(x,v),p3[u,v])
        dirs=direction.get((u,v),0)
        if not dirs:add(H[u],-B(u,v))
        else:
            assert dirs in (1,2)
            a,b=sorted((u,v))
            if dirs==2:a,b=b,a
            add(H[u],-B(u,v),-p2[a,b])
        add(-D[u,v][3],p3[u,v])
    for u,v in pairs:add(-p3[u,v],-p3[v,u])
    # Choose the first eligible tight anchor each time. The triangle
    # depth clauses above give the required sum of the three gap heights.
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

for m in (102,101):
    C,e=build(m)
    basehash=sha256()
    for c in C.f:basehash.update((' '.join(map(str,c))+' 0\n').encode())
    print("m",m,"vars",C.n,"clauses",len(C.f),"base",basehash.hexdigest(),flush=True)
    secs=min(105,max(1,247-(monotonic()-start)))
    with Solver(name='g4',bootstrap_with=C.f,with_proof=True) as S:
        alarm=Timer(secs,S.interrupt);alarm.start()
        try:ans=S.solve_limited(expect_interrupt=True)
        finally:alarm.cancel();alarm.join()
        print("search",m,ans,S.accum_stats(),"elapsed",round(monotonic()-start,1),flush=True)
        if ans is False:
            pr=S.get_proof() or []
            print("checked",m,verify(C,pr),"RUP additions; proof SHA256",
                  sha256(('\n'.join(pr)+'\n').encode()).hexdigest(),
                  "elapsed",round(monotonic()-start,1),flush=True)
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
