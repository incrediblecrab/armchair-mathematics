```python
from itertools import combinations
from collections import Counter, defaultdict
from time import monotonic
import hashlib
from pysat.solvers import Glucose4, Minisat22
from pysat.card import CardEnc, EncType

# Check several words in ONE CNF. Core positions and outsider placements
# are shared; consequences that depend on the word have a selector guard.
class Q:
    def __init__(self): self.n=0; self.f=[]
    def v(self): self.n+=1; return self.n
    def add(self,*l): self.f.append(list(l))
    def cap(self,l,k):
        if len(l)<=k:return
        if k==1 and len(l)<=14:
            for a,b in combinations(l,2):self.add(-a,-b)
        else:
            c=CardEnc.atmost(lits=l,bound=k,top_id=self.n,encoding=EncType.seqcounter)
            self.n=max(self.n,c.nv);self.f.extend(c.clauses)

def graph(n,direct):
    q=Q();E=[[0]*n for _ in range(n)]
    for i,j in combinations(range(n),2):E[i][j]=E[j][i]=q.v()
    if direct:
        for i,j,k,l in combinations(range(n),4):q.add(-E[i][j],-E[j][k],-E[k][l],-E[i][l])
    else:
        for i,j in combinations(range(n),2):
            c=q.v()
            for h in range(n):
                if h not in (i,j):q.add(-E[i][h],-E[j][h],c if i<h<j else -c)
    L=R={}
    for h in range(2,11):
        l={};r={}
        for span in range(h-1,n):
            for i in range(n-span):
                j=i+span
                for D,P,prev,inner in ((l,R,(i,j-1),(i+1,j)),(r,L,(i+1,j),(i,j-1))):
                    cl=[E[i][j]]
                    if h>2:cl.append(-P[inner])
                    if h<10:
                        v=D[i,j]=q.v();cl.append(v)
                        if prev in D:q.add(-D[prev],v)
                    q.add(*cl)
        L,R=l,r
    return q,E

def branches(a,b):
    d=a+b;W=[]
    for aa in combinations(range(d),a):
        w=['B']*d
        for i in aa:w[i]='A'
        f=k=0
        for c in w:
            if c=='A':f+=1
            elif f:f-=1;k+=1
        if k==min(a,b):W.append(''.join(w))
    assert len(W)==4862
    M=(1<<len(W))-1
    A=[sum(1<<j for j,w in enumerate(W) if w[i]=='A') for i in range(d)]
    for t in range(11):
        o=list(range(d-t,d))+list(range(d-t))
        e=[[M&~(A[min(i,j)]&~A[max(i,j)]) for j in o] for i in o]
        L=R=[[M]*d for _ in o]
        for h in range(2,11):
            l=[[0]*d for _ in o];r=[[0]*d for _ in o]
            for s in range(h-1,d):
                for i in range(d-s):
                    j=i+s
                    l[i][j]=l[i][j-1]|(e[i][j]&R[i+1][j])
                    r[i][j]=r[i+1][j]|(e[i][j]&L[i][j-1])
            L,R=l,r
        v=M
        for i in range(d):v&=~(L[i][-1]|R[0][i])
        yield t,[w for j,w in enumerate(W) if v>>j&1]

PS={}
def projection(w,t,ts,colors=False):
    k=len(w)+1;n=k+len(ts)
    if n not in PS:
        q,E=graph(n,True);PS[n]=Minisat22(bootstrap_with=q.f),E
    s,E=PS[n];z=[]
    for g in range(k+1):
        z.extend(k+j for j,x in enumerate(ts) if x//2==g)
        if g<k:z.append(g)
    p=[z.index(i) for i in range(n)];ass=[]
    for i,j in combinations(range(n),2):
        v=E[p[i]][p[j]]
        if t in (i,j):ass.append(v if j<k else -v)
        elif j<k:
            a,b=sorted(((i-t-1)%k,(j-t-1)%k))
            if w[a]!='A' or w[b]!='B':ass.append(-v)
        elif i<k:
            before=(p[i]-p[t])%n<(p[j]-p[t])%n
            if before!=(ts[j-k]%2==0):ass.append(-v)
    ok,trail=s.propagate(assumptions=ass)
    if not ok:return None
    if not colors:return True
    lits=set(trail)|set(ass)
    return {(i,j):int(E[p[i]][p[j]] in lits)-int(-E[p[i]][p[j]] in lits)
            for i,j in combinations(range(n),2)}

def prepare(w,t):
    d=len(w);k=d+1;m=30-d;c={};one={};pair=[]
    core=projection(w,t,[],True)
    if core is None:return core,c,one,pair
    for x in range(2*(k+1)):
        lim=min(m,10-t) if x//2<=t else m
        if not lim:continue
        z=projection(w,t,[x],True)
        if z is None:continue
        one[x]=z;lo=1;hi=lim+1
        while hi-lo>1:
            h=(lo+hi)//2
            if projection(w,t,[x]*h) is None:hi=h
            else:lo=h
        c[x]=lo
    for x,y in combinations(c,2):
        if projection(w,t,[x,y]) is None and (x//2!=y//2 or projection(w,t,[y,x]) is None):
            pair.append((x,y))
    return core,c,one,pair

def make(t,ws,data):
    q,E=graph(31,False);k=18;m=13
    sel={w:q.v() for w in ws};q.add(*sel.values());q.cap(list(sel.values()),1)
    cap={}
    for w in ws:
        for x,h in data[w][1].items():cap[x]=max(cap.get(x,0),h)
    def mx(a,b):
        pre=sum(c for x,c in cap.items() if a<=x//2<b and x//2<=t)
        post=sum(c for x,c in cap.items() if a<=x//2<b and x//2>t)
        return min(m,min(10-t,pre)+post)
    if mx(0,k+1)<m:q.add();return q,E
    C=[{p:q.v() for p in range(j,j+m+1) if m-mx(j+1,k+1)<=p-j<=mx(0,j+1)} for j in range(k)]
    V=[{} for _ in range(31)]
    for x in sorted(cap):
        g=x//2
        for p in range(g,g+m):
            if p-g<mx(0,g+1) and m-1-(p-g)<mx(g,k+1):V[p][x]=q.v()
    for j,c in enumerate(C):
        q.add(*c.values());q.cap(list(c.values()),1)
        if j:
            for p,u in c.items():q.add(-u,*[v for h,v in C[j-1].items() if h<p])
    for p,u in enumerate(V):
        ls=list(u.values())+[c[p] for c in C if p in c]
        q.add(*ls);q.cap(ls,1)
        for x,v in u.items():
            g=x//2
            if g:q.add(-v,*[z for h,z in C[g-1].items() if h<p])
            if g<k:q.add(-v,*[z for h,z in C[g].items() if h>p])
    use={}
    for x in sorted(cap):
        ls=[u[x] for u in V if x in u];v=use[x]=q.v()
        q.cap(ls,cap[x])
        for a in ls:q.add(-a,v)
        q.add(-v,*ls)
    Y=[[q.v() for _ in range(31)] for _ in range(k)]
    for j,c in enumerate(C):
        for p,u in c.items():
            for h in range(31):
                if p!=h:q.add(-u,-Y[j][h],E[p][h]);q.add(-u,Y[j][h],-E[p][h])
    Z={}
    for i,j in combinations(range(k),2):
        e=Z[i,j]=q.v()
        for a,b in ((i,j),(j,i)):
            for p,u in C[a].items():q.add(-u,-e,Y[b][p]);q.add(-u,e,-Y[b][p])
    # Deduplicate conditional clauses. Clauses valid for every word
    # become unconditional. Missing tighter per-word multiplicity caps
    # only relax the CNF, so cannot cause a false UNSAT.
    cond=defaultdict(list)
    for w in ws:
        core,c,one,pairs=data[w];s=sel[w]
        if core is None:q.add(-s);continue
        def put(*cl):cond[cl].append(s)
        for x,u in use.items():
            if x not in c:put(-u)
        for x,y in pairs:put(-use[x],-use[y])
        for ij,e in Z.items():
            if core[ij]:put(core[ij]*e)
            else:
                for x,z in one.items():
                    if z[ij]:put(-use[x],z[ij]*e)
        for p,opts in enumerate(V):
            for x,v in opts.items():
                if x not in one:continue
                for i in range(k):
                    sg=one[x][i,k]
                    if sg:put(-v,sg*Y[i][p])
    for cl,guards in cond.items():
        if len(guards)==len(ws):q.add(*cl)
        else:
            for s in guards:q.add(-s,*cl)
    # Any actual blue graph on the 17 neighbors has an eight-matching.
    # Shared matching indicators needn't designate which class is smaller.
    inc=[[] for _ in range(k)];ms=[]
    for (i,j),e in Z.items():
        if t in (i,j):continue
        if not any(data[w][0] is not None and data[w][0][i,j]>=0 for w in ws):continue
        v=q.v();ms.append(v);inc[i].append(v);inc[j].append(v);q.add(-v,e)
    for l in inc:q.cap(l,1)
    if len(ms)<8:q.add()
    else:q.cap([-u for u in ms],len(ms)-8)
    return q,E

def rup(f,pf):
    digest=hashlib.sha256();n=0
    with Minisat22(bootstrap_with=f) as ck:
        bottom=ck.get_status() is False
        for line in (pf or [])+['0']:
            if line.startswith('d'):continue
            *c,zero=map(int,line.split());assert zero==0
            if not bottom:
                ok,_=ck.propagate(assumptions=[-u for u in c]);assert not ok
                bottom=not ck.add_clause(c,no_return=False)
            digest.update((line+'\n').encode());n+=1
        assert bottom
    return n,digest.hexdigest()

def verify(edges):
    print('BLUE',sorted(edges),flush=True)
    red=[[i!=j and (min(i,j),max(i,j)) not in edges for j in range(31)] for i in range(31)]
    x=y=0
    for a,b,c,d,e,f,g,h,i,j in combinations(range(31),10):
        if red[a][j]:
            x+=red[b][j] and red[b][i] and red[c][i] and red[c][h] and red[d][h] and red[d][g] and red[e][g] and red[e][f]
            y+=red[a][i] and red[b][i] and red[b][h] and red[c][h] and red[c][g] and red[d][g] and red[d][f] and red[e][f]
    z=sum((i,j) in edges and (j,k) in edges and (k,l) in edges and (i,l) in edges for i,j,k,l in combinations(range(31),4))
    print('certificate',x,y,z,flush=True);assert x==y==z==0

B=defaultdict(list)
for a,b in ((8,9),(9,8)):
    for t,ws in branches(a,b):B[t]+=ws
assert sum(map(len,B.values()))==1016
start=monotonic();done=[];unknown=[]
for t in range(10,-1,-1):
    if monotonic()-start>244:break
    data={w:prepare(w,t) for w in sorted(B[t])}
    remain=set(data);groups=[]
    while remain:
        seed=min(remain);remain.remove(seed);group=[seed]
        while remain and len(group)<4:
            def distance(w):
                return sum(5*len(set(data[w][1])^set(data[v][1]))+sum(x!=y for x,y in zip(w,v)) for v in group)
            u=min(remain,key=lambda w:(distance(w),w));remain.remove(u);group.append(u)
        groups.append(tuple(group))
    for ix,ws in enumerate(groups):
        if monotonic()-start>250:break
        q,E=make(t,ws,data)
        with Glucose4(bootstrap_with=q.f,with_proof=True) as s:
            s.conf_budget(30000);ans=s.solve_limited()
            if ans is True:
                M=set(s.get_model());verify({(i,j) for i,j in combinations(range(31),2) if E[i][j] in M})
                raise SystemExit
            if ans is None:unknown.append((t,ix));continue
            n,h=rup(q.f,s.get_proof());done.append((t,ix,ws,n,h))
    print('t',t,'groups',len(groups),'checked words',sum(len(ws) for tt,ix,ws,n,h in done if tt==t),
          'open group indices',[ix for tt,ix in unknown if tt==t],
          'elapsed',round(monotonic()-start,1),flush=True)
print('checked by cut',sorted(Counter(t for t,ix,ws,n,h in done for _ in ws).items()),
      'RUP additions',sum(n for t,ix,ws,n,h in done),
      'aggregate',hashlib.sha256(repr(done).encode()).hexdigest(),
      'verified group indices',[(t,ix) for t,ix,ws,n,h in done],flush=True)
```
