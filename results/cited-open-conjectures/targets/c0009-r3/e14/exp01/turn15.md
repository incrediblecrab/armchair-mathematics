```python
from itertools import combinations
from collections import Counter
import hashlib, time
from pysat.solvers import Minisat22, Glucose4
from pysat.card import CardEnc, EncType

# A placement is a walk through the gaps. A transition (g,a,b)
# places b-a outsiders in gap g, at physical positions g+a,...,g+b-1.
# Conditional on that transition the ENTIRE repeated-gap projection
# has a fixed order; transfer its propagated edge colors, not just
# those from singleton projections.
class Q:
    def __init__(self):self.n=1;self.f=[[1]]
    def v(self):self.n+=1;return self.n
    def add(self,*c):
        if 1 not in c:self.f.append([x for x in c if x!=-1])
    def amo(self,l):
        if len(l)<2:return
        if len(l)<=12:
            for a,b in combinations(l,2):self.add(-a,-b)
        else:
            c=CardEnc.atmost(lits=l,bound=1,top_id=self.n,encoding=EncType.seqcounter)
            self.n=max(self.n,c.nv);self.f.extend(c.clauses)

def graph(n,direct=False):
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
    for t in range(11 if d==17 else 10):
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
        for j,w in enumerate(W):
            if (v>>j)&1 and (d!=18 or t!=9 or w<=w[::-1].translate(str.maketrans('AB','BA'))):yield w,t

cache={}
def project(w,t,types):
    d=len(w);k=d+1;n=k+len(types)
    if n not in cache:
        q,E=graph(n,True);cache[n]=Minisat22(bootstrap_with=q.f),E
    s,E=cache[n]
    seq=[]
    for g in range(k+1):
        seq.extend(k+j for j,(gap,side) in enumerate(types) if gap==g)
        if g<k:seq.append(g)
    p=[seq.index(i) for i in range(n)]
    ass=[]
    for i,j in combinations(range(n),2):
        v=E[p[i]][p[j]]
        if t in (i,j):ass.append(v if j<k else -v)
        elif j<k:
            a,b=sorted(((i-t-1)%k,(j-t-1)%k))
            if w[a]!='A' or w[b]!='B':ass.append(-v)
        elif i<k:
            side=types[j-k][1]
            if side>=0 and (((p[i]-p[t])%n<(p[j]-p[t])%n)!=(side==0)):ass.append(-v)
    ok,trail=s.propagate(assumptions=ass)
    if not ok:return None
    vals=set(trail)|set(ass)
    out={}
    for i,j in combinations(range(n),2):
        v=E[p[i]][p[j]]
        if v in vals:out[i,j]=1
        elif -v in vals:out[i,j]=-1
    return out

def instance(w,t):
    n=31;d=len(w);k=d+1;m=n-k;q,E=graph(n)
    core=project(w,t,[])
    if core is None:q.add();return q,E
    P={};side={};cap=[]
    for g in range(k+1):
        lim=min(m,10-t) if d==17 and g<=t else m
        opts=[s for s in (0,1) if lim and project(w,t,[(g,s)]) is not None]
        if not opts:cap.append(0);continue
        side[g]=opts[0] if len(opts)==1 else -1
        c=0
        for h in range(1,lim+1):
            z=project(w,t,[(g,side[g])]*h)
            if z is None:break
            P[g,h]=z;c=h
        cap.append(c)
    def mx(i,j):
        a=sum(cap[g] for g in range(i,j) if g<=t)
        b=sum(cap[g] for g in range(i,j) if g>t)
        return b+(min(10-t,a) if d==17 else a)
    if mx(0,k+1)<m:q.add();return q,E
    shifts=[]
    for g in range(k+2):
        dom=[a for a in range(m+1) if a<=mx(0,g) and m-a<=mx(g,k+1)]
        if g and cap[g-1]==0:
            assert list(shifts[-1])==dom
            shifts.append(shifts[-1]);continue
        S={a:(1 if len(dom)==1 else q.v()) for a in dom};shifts.append(S)
        q.add(*S.values());q.amo(list(S.values()))
    C=[{g+a:u for a,u in shifts[g+1].items()} for g in range(k)]
    Y=[[q.v() for _ in range(n)] for _ in range(k)]
    for j,c in enumerate(C):
        for p,u in c.items():
            for i in range(n):
                if p!=i:q.add(-u,-Y[j][i],E[p][i]);q.add(-u,Y[j][i],-E[p][i])
    Z={}
    for ij in combinations(range(k),2):
        i,j=ij;e=Z[ij]=q.v()
        if ij in core:q.add(core[ij]*e)
        for a,b in ((i,j),(j,i)):
            for p,u in C[a].items():q.add(-u,-e,Y[b][p]);q.add(-u,e,-Y[b][p])
    used={}
    for g,c in enumerate(cap):
        if not c:continue
        s0,s1=shifts[g:g+2];left={a:[] for a in s0};right={b:[] for b in s1}
        counts={h:[] for h in range(c+1)}
        for a,u in s0.items():
            for b,v in s1.items():
                h=b-a
                if not 0<=h<=c:
                    q.add(-u,-v);continue
                if u==1:vx=v
                elif v==1:vx=u
                else:
                    vx=q.v();q.add(-vx,u);q.add(-vx,v);q.add(-u,-v,vx)
                left[a].append(vx);right[b].append(vx);counts[h].append(vx)
                if h:
                    for (i,j),sg in P[g,h].items():
                        if j<k:continue
                        lit=Y[i][g+a+j-k] if i<k else E[g+a+i-k][g+a+j-k]
                        q.add(-vx,sg*lit)
        for a,ls in left.items():q.add(-s0[a],*ls)
        for b,ls in right.items():q.add(-s1[b],*ls)
        ug=used[g]=q.v()
        for h,ls in counts.items():
            for v in ls:q.add(-v,ug if h else -ug)
            if not h or not ls:continue
            u=q.v()
            for v in ls:q.add(-v,u)
            for ij,sg in P[g,h].items():
                if ij in Z and ij not in core:q.add(-u,sg*Z[ij])
    for g,h in combinations(used,2):
        z=project(w,t,[(g,side[g]),(h,side[h])])
        if z is None:q.add(-used[g],-used[h]);continue
        for ij,s in z.items():
            if ij in Z and ij not in core and ij not in P[g,1] and ij not in P[h,1]:
                q.add(-used[g],-used[h],s*Z[ij])
    by=[[] for _ in w]
    for i,j in combinations(range(d),2):
        if w[i]=='A' and w[j]=='B':
            a,b=sorted(((t+1+i)%k,(t+1+j)%k))
            v=q.v();q.add(-v,Z[a,b]);by[i].append(v);by[j].append(v)
    for i,ls in enumerate(by):
        q.amo(ls)
        if w.count(w[i])<=d//2:q.add(*ls)
    return q,E

def checked(f,proof):
    sha=hashlib.sha256();cnt=0
    with Minisat22(bootstrap_with=f) as ck:
        bottom=ck.get_status() is False
        for ln in proof+['0']:
            if ln.startswith('d'):continue
            c=list(map(int,ln.split()));assert c.pop()==0
            if not bottom:
                ok,_=ck.propagate(assumptions=[-u for u in c]);assert not ok
                bottom=not ck.add_clause(c,no_return=False)
            sha.update((ln+'\n').encode());cnt+=1
        assert bottom
    return cnt,sha.hexdigest()

def verify(B):
    import math
    print('BLUE',sorted(B),flush=True)
    red=[[i!=j and (min(i,j),max(i,j)) not in B for j in range(31)] for i in range(31)]
    c0=c1=0
    for a,b,c,d,e,f,g,h,i,j in combinations(range(31),10):
        if red[a][j]:
            c0+=red[b][j] and red[b][i] and red[c][i] and red[c][h] and red[d][h] and red[d][g] and red[e][g] and red[e][f]
            c1+=red[a][i] and red[b][i] and red[b][h] and red[c][h] and red[c][g] and red[d][g] and red[d][f] and red[e][f]
    cyc=sum((i,j) in B and (j,k) in B and (k,l) in B and (i,l) in B for i,j,k,l in combinations(range(31),4))
    print('certificate',math.comb(31,10),c0,c1,math.comb(31,4),cyc,flush=True)
    assert c0==c1==cyc==0

B=sorted([u for u in branches(9,9) if u[1]<=6],key=lambda u:(-u[1],u[0]))
jobs=[(i,B[i]) for i in [142]+list(range(144,206))]
start=time.monotonic();done=[];unknown=[]
for i,(w,t) in jobs:
    if time.monotonic()-start>252:break
    begin=time.monotonic();q,E=instance(w,t)
    with Glucose4(bootstrap_with=q.f,with_proof=True) as s:
        s.conf_budget(180000);ans=s.solve_limited()
        if ans is True:
            M=set(s.get_model())
            verify({(i,j) for i,j in combinations(range(31),2) if E[i][j] in M})
            break
        if ans is None:unknown.append(i)
        else:
            num,h=checked(q.f,s.get_proof() or [])
            done.append((i,w,t,num,h))
    if len(done)+len(unknown)<=4 or (len(done)+len(unknown))%5==0:
        print('index',i,'answer',ans,'branch seconds',round(time.monotonic()-begin,2),
              'verified',len(done),'total seconds',round(time.monotonic()-start,1),flush=True)
print('checked indices',[x[0] for x in done],'additions',sum(x[3] for x in done),
      'aggregate',hashlib.sha256(repr(done).encode()).hexdigest(),
      'budget indices',unknown,flush=True)
```
