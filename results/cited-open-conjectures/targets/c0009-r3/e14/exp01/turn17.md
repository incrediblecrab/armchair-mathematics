```python
from itertools import combinations
from collections import Counter
from time import monotonic
import hashlib
from pysat.solvers import Minisat22, Glucose4
from pysat.card import CardEnc, EncType

# Use named vertices for both chains. A path has a central directed edge:
# four red edges extend outward from it and four inward. Compute these
# two four-step closures instead of propagating lengths up to nine.
# The same comparison literals control the red extensions and blue perimeters.
class Q:
    def __init__(self): self.n=1; self.f=[[1]]
    def var(self): self.n+=1; return self.n
    def add(self,*c):
        if 1 not in c:self.f.append([x for x in c if x!=-1])
    def cap(self,l,k):
        if len(l)<=k:return
        if k==1 and len(l)<=14:
            for a,b in combinations(l,2):self.add(-a,-b)
        else:
            cf=CardEnc.atmost(lits=l,bound=k,top_id=self.n,encoding=EncType.seqcounter)
            self.n=max(self.n,cf.nv);self.f.extend(cf.clauses)

def base(n):
    q=Q();E=[[0]*n for _ in range(n)]
    for i,j in combinations(range(n),2):E[i][j]=E[j][i]=q.var()
    for i,j,k,l in combinations(range(n),4):q.add(-E[i][j],-E[j][k],-E[k][l],-E[l][i])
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
                        u=D[i,j]=q.var();cl.append(u)
                        if prev in D:q.add(-D[prev],u)
                    q.add(*cl)
        L,R=l,r
    return q,E

cache={}
def project(w,t,ts):
    k=len(w)+1;n=k+len(ts)
    if n not in cache:
        q,E=base(n);cache[n]=Minisat22(bootstrap_with=q.f),E
    s,E=cache[n];seq=[]
    for g in range(k+1):
        seq.extend(k+j for j,x in enumerate(ts) if x//2==g)
        if g<k:seq.append(g)
    p=[seq.index(i) for i in range(n)];ass=[]
    for i,j in combinations(range(n),2):
        v=E[p[i]][p[j]]
        if t in (i,j):ass.append(v if j<k else -v)
        elif j<k:
            a,b=sorted(((i-t-1)%k,(j-t-1)%k))
            if w[a]!='A' or w[b]!='B':ass.append(-v)
        elif i<k:
            early=(p[i]-p[t])%n<(p[j]-p[t])%n
            if early!=(ts[j-k]%2==0):ass.append(-v)
    ok,trail=s.propagate(assumptions=ass)
    if not ok:return None
    vals=set(ass)|set(trail)
    return {(i,j):int(E[p[i]][p[j]] in vals)-int(-E[p[i]][p[j]] in vals)
            for i,j in combinations(range(n),2)}

def endpoint_words(t):
    W=[]
    for aa in combinations(range(18),9):
        if any(x>2*i for i,x in enumerate(aa)):continue
        w=['B']*18
        for i in aa:w[i]='A'
        W.append(''.join(w))
    assert len(W)==4862
    M=(1<<len(W))-1
    A=[sum(1<<j for j,w in enumerate(W) if w[i]=='A') for i in range(18)]
    o=list(range(18-t,18))+list(range(18-t))
    e=[[M&~(A[min(i,j)]&~A[max(i,j)]) for j in o] for i in o]
    L=R=[[M]*18 for _ in o]
    for h in range(2,11):
        l=[[0]*18 for _ in o];r=[[0]*18 for _ in o]
        for s in range(h-1,18):
            for i in range(18-s):
                j=i+s
                l[i][j]=l[i][j-1]|(e[i][j]&R[i+1][j])
                r[i][j]=r[i+1][j]|(e[i][j]&L[i][j-1])
        L,R=l,r
    for i in range(18):M&=~(L[i][-1]|R[0][i])
    return sorted(w for j,w in enumerate(W) if M>>j&1)

def instance(w,t):
    q=Q();d=len(w);k=d+1;m=30-d;n=31
    one={};cap={};core=project(w,t,[])
    for x in range(2*(k+1)):
        z=project(w,t,[x])
        if z is None:continue
        one[x]=z;lo=1;hi=m+1
        while hi-lo>1:
            h=(lo+hi)//2
            if project(w,t,[x]*h) is None:hi=h
            else:lo=h
        cap[x]=lo
    P={(x,y):project(w,t,[x,y]) for x in cap for y in cap if x//2<=y//2}
    def mx(a,b):return sum(c for x,c in cap.items() if a<=x//2<b)
    V=[{x:q.var() for x in cap if mx(0,x//2+1)>j and mx(x//2,k+1)>m-1-j} for j in range(m)]
    use={}
    for x,c in cap.items():
        ls=[v[x] for v in V if x in v];q.cap(ls,c);u=use[x]=q.var()
        for v in ls:q.add(-v,u)
        q.add(-u,*ls)
    gs=[]
    for j,u in enumerate(V):
        q.add(*u.values());q.cap(list(u.values()),1)
        row={}
        for g in sorted({x//2 for x in u}):
            ls=[v for x,v in u.items() if x//2==g]
            v=row[g]=ls[0] if len(ls)==1 else q.var()
            if len(ls)>1:
                for a in ls:q.add(-a,v)
                q.add(-v,*ls)
        if j:
            for g,v in row.items():q.add(-v,*[z for h,z in gs[-1].items() if h<=g])
        gs.append(row)
    E=[[0]*n for _ in range(n)]
    def val(signs):
        return 1 if signs=={1} else -1 if signs=={-1} else q.var()
    for i,j in combinations(range(n),2):
        if j<k:v=val({core[i,j]})
        elif i<k:
            u=V[j-k];v=val({one[x][i,k] for x in u})
            for x,a in u.items():
                z=one[x][i,k]
                if z:q.add(-a,z*v)
        else:
            opts=[(x,y,P[x,y]) for x in V[i-k] for y in V[j-k] if (x,y) in P]
            v=val({z[k,k+1] for x,y,z in opts if z is not None})
            for x,y,z in opts:
                a,b=V[i-k][x],V[j-k][y]
                if z is None:q.add(-a,-b)
                else:
                    if z[k,k+1]:q.add(-a,-b,z[k,k+1]*v)
                    for h in range(k):
                        for l,o,T in ((k,i,x),(k+1,j,y)):
                            if z[h,l] and not one[T][h,k]:q.add(-a,-b,z[h,l]*E[h][o])
        E[i][j]=E[j][i]=v
    for ij in combinations(range(k),2):
        if core[ij]:continue
        i,j=ij;v=E[i][j]
        for x,z in one.items():
            if z[ij]:q.add(-use[x],z[ij]*v)
        for x,y in combinations(cap,2):
            zs=[P[x,y]]
            if x//2==y//2:zs.append(P[y,x])
            ss={z[ij] for z in zs if z is not None}
            if len(ss)==1:
                s=next(iter(ss))
                if s and not one[x][ij] and not one[y][ij]:q.add(-use[x],-use[y],s*v)
    inc=[[] for _ in w]
    for i,j in combinations(range(d),2):
        if w[i]=='A' and w[j]=='B':
            a,b=(t+1+i)%k,(t+1+j)%k
            if E[a][b]!=-1:
                v=q.var();q.add(-v,E[a][b]);inc[i].append(v);inc[j].append(v)
    for vs in inc:q.add(*vs);q.cap(vs,1)
    # P0[a,b] says named vertex a is physically before named vertex b.
    P0=[[0]*n for _ in range(n)]
    for a,b in combinations(range(n),2):
        if a>=k or b<k:v=1
        else:
            row=gs[b-k];s={a<g for g in row}
            v=1 if s=={True} else -1 if s=={False} else q.var()
            if abs(v)>1:
                for g,u in row.items():q.add(-u,v if a<g else -v)
        P0[a][b]=v;P0[b][a]=-v
    # Each arc (a,b)->(b,c) means a,b,c traverse two nested
    # red edges inward. The order guard refers only to the 3 vertices.
    arcs=[];diag={}
    for i,j in combinations(range(n),2):diag[i,j]=q.var()
    for i,j,h in combinations(range(n),3):
        for a,b,c in ((i,j,h),(j,i,h),(i,h,j),(h,i,j),(j,h,i),(h,j,i)):
            u,v=P0[a][b],P0[b][c]
            if -1 in (u,v):continue
            g=tuple(-x for x in (u,v) if x!=1)
            for x,y,z,s in ((a,c,b,1),(a,b,c,-1),(b,c,a,-1)):
                q.add(*g,-E[x][z],-E[z][y],s*diag[min(x,y),max(x,y)])
            for x,y in ((a,c),(c,a)):
                if E[x][y]!=1 and E[y][b]!=1:arcs.append(((x,y),(y,b),g))
    # For a directed edge e, I[e] and O[e] count possible inward
    # and outward extensions. Five red edges reaching e from each
    # direction (including e twice) give exactly nine red edges.
    start={(a,b):-E[a][b] for a in range(n) for b in range(n) if a!=b and E[a][b]!=1}
    A=B=start
    for depth in range(4):
        na={};nb={}
        for e,f,g in arcs:
            if f in A:
                if e not in na:na[e]=q.var()
                q.add(*g,-A[f],-start[e],na[e])
            if e in B:
                if f not in nb:nb[f]=q.var()
                q.add(*g,-B[e],-start[f],nb[f])
        A,B=na,nb
    for e in A.keys()&B.keys():q.add(-A[e],-B[e])
    return q,E,V

def check(f,pf):
    h=hashlib.sha256();n=0
    with Minisat22(bootstrap_with=f) as s:
        bottom=s.get_status() is False
        for line in (pf or [])+['0']:
            if line.startswith('d'):continue
            *c,end=map(int,line.split());assert end==0
            if not bottom:
                ok,_=s.propagate(assumptions=[-u for u in c]);assert not ok
                bottom=not s.add_clause(c,no_return=False)
            h.update((line+'\n').encode());n+=1
        assert bottom
    return n,h.hexdigest()

def verify(M,E,V):
    k=31-len(V)
    ts=[next(x for x,v in u.items() if v in M) for u in V]
    order=[]
    for g in range(k+1):
        order.extend(k+j for j,x in enumerate(ts) if x//2==g)
        if g<k:order.append(g)
    B={(i,j) for i,j in combinations(range(31),2) if E[order[i]][order[j]] in M}
    print('BLUE',sorted(B),flush=True)
    red=[[i!=j and (min(i,j),max(i,j)) not in B for j in range(31)] for i in range(31)]
    x=y=0
    for a,b,c,d,e,f,g,h,i,j in combinations(range(31),10):
        if red[a][j]:
            x+=red[b][j] and red[b][i] and red[c][i] and red[c][h] and red[d][h] and red[d][g] and red[e][g] and red[e][f]
            y+=red[a][i] and red[b][i] and red[b][h] and red[c][h] and red[c][g] and red[d][g] and red[d][f] and red[e][f]
    cyc=sum((i,j) in B and (j,k) in B and (k,l) in B and (i,l) in B for i,j,k,l in combinations(range(31),4))
    print('red traversals',x,y,'blue perimeters',cyc,flush=True)
    assert x==y==cyc==0

B0=endpoint_words(0);B1=endpoint_words(1)
assert (len(B0),len(B1))==(46,23)
# In the sorted batch of turn 14, cut 1 occupies indices 137..159.
jobs=[(w,1) for w in B1[-3:]]+[(w,0) for w in reversed(B0)]
start=monotonic();done=[];budget=[]
for w,t in jobs:
    if monotonic()-start>252:break
    begin=monotonic();q,E,V=instance(w,t)
    with Glucose4(bootstrap_with=q.f,with_proof=True) as s:
        s.conf_budget(55000);ans=s.solve_limited()
        if ans is True:verify(set(s.get_model()),E,V);break
        if ans is False:
            a,h=check(q.f,s.get_proof());done.append((w,t,a,h))
        else:budget.append((w,t))
    print(w,t,ans,'clauses',len(q.f),'seconds',round(monotonic()-begin,2),flush=True)
print('checked',[(w,t) for w,t,a,h in done],'additions',sum(a for w,t,a,h in done),
      'aggregate',hashlib.sha256(repr(done).encode()).hexdigest(),'timeouts',budget,flush=True)
```
