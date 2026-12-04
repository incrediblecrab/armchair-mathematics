```python
from itertools import combinations
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4

# If uv is blue and u,X,Y,v occur in that circular order, with
# u blue-complete to X and v blue-complete to Y, then X x Y is red.
# When X and Y are separated in the ORIGINAL LINEAR order, five
# vertices of each give the literal red traversal 0,9,1,8,...,4,5.
# Test these redundant consequences on the difficult endpoint branches.
class CNF:
    def __init__(self):
        self.n=1
        self.f=[[1]]
    def var(self):
        self.n+=1
        return self.n
    def add(self,*c):
        if 1 not in c:
            self.f.append([x for x in c if x!=-1])
    def card(self,lits,bound,lower=False):
        if (lower and bound<=0) or (not lower and bound>=len(lits)):return
        ff=(CardEnc.atleast if lower else CardEnc.atmost)(
            lits=lits,bound=bound,top_id=self.n,encoding=EncType.cardnetwrk)
        self.n=max(self.n,ff.nv)
        self.f.extend(ff.clauses)

def graph(d,mode):
    q=CNF();n=31
    E=[[0]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        E[i][j]=E[j][i]=q.var()
    D={}
    for i,j in combinations(range(n),2):
        v=D[i,j]=q.var()
        for h in range(n):
            if h!=i and h!=j:q.add(-E[i][h],-E[j][h],v if i<h<j else -v)
    L=R=None
    for h in range(2,11):
        l={};r={}
        for span in range(h-1,n):
            for i in range(n-span):
                j=i+span
                for V,P,old,inner in ((l,R,(i,j-1),(i+1,j)),(r,L,(i+1,j),(i,j-1))):
                    cl=[E[i][j]]
                    if h>2:cl.append(-P[inner])
                    if h<10:
                        v=V[i,j]=q.var();cl.append(v)
                        if old in V:q.add(-V[old],v)
                    q.add(*cl)
        L,R=l,r
    # Thresholds are forward implications only: reaching count five
    # forces the indicator, and the indicators are used negatively.
    F={}
    if mode:
        for i in range(n):
            for line in (list(range(i)),list(range(i-1,-1,-1)),
                         list(range(i+1,n)),list(range(n-1,i,-1))):
                prev=[1]+[-1]*5;used=[]
                for j in line:
                    used.append(j)
                    nxt=[1]
                    for h in range(1,6):
                        if len(used)<h:
                            nxt.append(-1);continue
                        if prev[h]==-1 and prev[h-1]==1:
                            nxt.append(E[i][j]);continue
                        v=q.var();q.add(-prev[h],v);q.add(-prev[h-1],-E[i][j],v)
                        nxt.append(v)
                    prev=nxt
                    if len(used)>=5:F[i,min(used),max(used)]=prev[5]
        for i,j in combinations(range(n),2):
            def rect(u,l,r,v,a,b):
                if r-l>=4 and b-a>=4:
                    q.add(-E[i][j],-F[u,l,r],-F[v,a,b])
            rect(i,0,i-1,j,j+1,n-1)
            for s in range(i+1,j):rect(i,i+1,s,j,s+1,j-1)
            for s in range(j+1,n):rect(j,j+1,s,i,s+1,n-1)
            for s in range(i):rect(j,0,s,i,s+1,i-1)
    if mode==2:
        for i in range(n):
            q.card([E[i][j] for j in range(n) if j!=i],d)
        q.card([E[i][j] for i,j in combinations(range(n),2)],253,True)
    return q,E,D

def labels(w,t,g,side):
    d=len(w);k=d+1
    z=list(range(d-t,d))+[-1]+list(range(d-t))
    z.insert(g,-2)
    n=len(z);p=z.index(-1);o=z.index(-2)
    red=[[False]*n for _ in z]
    for i,j in combinations(range(n),2):
        a,b=sorted((z[i],z[j]))
        if a>=0:red[i][j]=(w[a]!='A' or w[b]!='B')
        elif a==-2:
            if b==-1:red[i][j]=True
            else:
                h=i+j-o
                red[i][j]=(((h-p)%n<(o-p)%n)!=(side==0))
    L=R=[[True]*n for _ in z]
    for h in range(2,11):
        l=[[False]*n for _ in z];r=[[False]*n for _ in z]
        for s in range(h-1,n):
            for i in range(n-s):
                j=i+s
                l[i][j]=l[i][j-1] or (red[i][j] and R[i+1][j])
                r[i][j]=r[i+1][j] or (red[i][j] and L[i][j-1])
        L,R=l,r
    return not any(L[i][-1] or R[0][i] for i in range(n))

def anchor(q,E,D,w,t,p):
    d=len(w);m=30-d
    # Read in circular order AFTER physical position p. Exactly d-t
    # neighbors are after p in linear order; exactly t precede it.
    physical=list(range(p+1,31))+list(range(p))
    limit=30-p
    alpha=[]
    for i in physical:
        # Positive diag means common neighbors inside the linear arc.
        # cw_before means common neighbors on the arc from p to i.
        u=E[p][i];cw_before=D[p,i] if p<i else -D[i,p]
        row=[]
        for edge,orient in ((u,-cw_before),(u,cw_before),(-u,cw_before),(-u,-cw_before)):
            a=q.var();q.add(-a,edge);q.add(-a,orient);q.add(-edge,-orient,a);row.append(a)
        alpha.append(row)
    ok=[[labels(w,t,g,s) for s in range(2)] for g in range(d+2)]
    state={(d,m):1}
    for pos in reversed(range(30)):
        for k in range(max(0,pos-m),min(d,pos)+1):
            o=pos-k
            if (pos==limit and k!=d-t) or (pos<limit and k>d-t) or (pos>limit and k<d-t):
                state[k,o]=-1;continue
            tr=[-1]*4
            if k<d:tr[int(w[k]=='B')]=state[k+1,o]
            if o<m:
                # k circular neighbors have been read. In linear
                # order the insertion gap depends on which side of p
                # this physical outsider occupies.
                g=(t+1+k) if pos<limit else (k-(d-t))
                if 0<=g<=d+1:
                    for side in range(2):
                        if ok[g][side]:tr[2+side]=state[k,o+1]
            v=state[k,o]=q.var()
            for a,c in zip(alpha[pos],tr):q.add(-v,-a,c)
    q.add(state[0,0])

def verify_sat(model,E):
    import math
    B={(i,j) for i,j in combinations(range(31),2) if E[i][j] in model}
    print('candidate BLUE',sorted(B),flush=True)
    red=[[i!=j and (min(i,j),max(i,j)) not in B for j in range(31)] for i in range(31)]
    # For even order both reflected traversals start with the same edge.
    c=[0,0]
    for z in combinations(range(31),10):
        a,b,c0,d,e,f,g,h,i,j=z
        if not red[a][j]:continue
        c[0]+=int(red[j][b] and red[b][i] and red[i][c0] and red[c0][h] and
                  red[h][d] and red[d][g] and red[g][e] and red[e][f])
        c[1]+=int(red[a][i] and red[i][b] and red[b][h] and red[h][c0] and
                  red[c0][g] and red[g][d] and red[d][f] and red[f][e])
    cycles=sum(all(edge in B for edge in ((i,j),(j,k),(k,l),(i,l)))
               for i,j,k,l in combinations(range(31),4))
    print('certificate',math.comb(31,10),c,math.comb(31,4),cycles,flush=True)
    assert c==[0,0] and cycles==0

cases=[('AAAAAAAAABBBBBBBB',0,0),('AAABAABAABBABBBBB',0,0),
       ('AAAAAAAABBBBBABBB',1,1),('AAAAAABAABBBBBBAB',1,3),
       ('AAAAAAAAABBBBBBBBB',0,0),('AAAAABAABBAABBBBBB',0,0),
       ('AAAAAAAAABBBBBBBBB',9,14)]
for w,t,p in cases:
    for mode in (0,1,2):
        start=monotonic();q,E,D=graph(len(w),mode);anchor(q,E,D,w,t,p)
        with Glucose4(bootstrap_with=q.f) as s:
            s.conf_budget(180000);ans=s.solve_limited()
            print(w,'t,p',t,p,'mode',mode,'clauses',len(q.f),'answer',ans,
                  'conflicts',s.accum_stats()['conflicts'],'sec',round(monotonic()-start,2),flush=True)
            if ans is True:
                verify_sat(set(s.get_model()),E);raise SystemExit
```
