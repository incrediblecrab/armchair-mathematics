```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4

# Group all words with a common anchor and cut in one four-letter decision
# diagram. The orientation of a RED diagonal records its allowed side of
# common blue neighbors. The orientation of a BLUE diagonal records its
# rank at both endpoints. These use the very same diagonal variable.
def words(d):
    W=[]
    for a in ([8,9] if d==17 else [9]):
        for aa in combinations(range(d),a):
            z=['B']*d
            for i in aa:z[i]='A'
            free=matched=0
            for c in z:
                if c=='A':free+=1
                elif free:free-=1;matched+=1
            if matched==min(a,d-a):W.append(''.join(z))
    return W

def forbidden(w,g=None,side=None):
    # Anchor is physical vertex 0. Test only definitely red edges.
    z=[-1]+list(range(len(w)))
    if g is not None:z.insert(1+g,-2)
    n=len(z);red=[[False]*n for _ in z]
    for i,j in combinations(range(n),2):
        a,b=z[i],z[j]
        if a==-1:red[i][j]=(b==-2)
        elif a==-2:red[i][j]=(side==0)
        elif b==-2:red[i][j]=(side==1)
        else:red[i][j]=(w[a]!='A' or w[b]!='B')
    L=R=[[True]*n for _ in z]
    for h in range(2,11):
        l=[[False]*n for _ in z];r=[[False]*n for _ in z]
        for s in range(h-1,n):
            for i in range(n-s):
                j=i+s
                l[i][j]=l[i][j-1] or (red[i][j] and R[i+1][j])
                r[i][j]=r[i+1][j] or (red[i][j] and L[i][j-1])
        L,R=l,r
    return any(L[i][-1] or R[0][i] for i in range(n))

def rootwords(d):
    W=words(d);N=len(W);M=(1<<N)-1
    A=[sum(1<<j for j,w in enumerate(W) if w[i]=='A') for i in range(d)]
    e=[[M&~(A[min(i,j)]&~A[max(i,j)]) for j in range(d)] for i in range(d)]
    L=R=[[M]*d for _ in range(d)]
    for h in range(2,11):
        l=[[0]*d for _ in range(d)];r=[[0]*d for _ in range(d)]
        for s in range(h-1,d):
            for i in range(d-s):
                j=i+s
                l[i][j]=l[i][j-1]|(e[i][j]&R[i+1][j])
                r[i][j]=r[i+1][j]|(e[i][j]&L[i][j-1])
        L,R=l,r
    good=M
    for i in range(d):good&=~(L[i][-1]|R[0][i])
    return [w for j,w in enumerate(W) if (good>>j)&1]

class Problem:
    def __init__(self):
        self.n=1;self.f=[[1]]
    def var(self):
        self.n+=1;return self.n
    def add(self,*c):
        if 1 not in c:self.f.append([x for x in c if x!=-1])
    def cap(self,l,k):
        if len(l)<=k:return
        f=CardEnc.atmost(lits=l,bound=k,top_id=self.n,encoding=EncType.seqcounter)
        self.n=max(self.n,f.nv);self.f.extend(f.clauses)

def base(d,mode):
    q=Problem();n=31
    E=[[0]*n for _ in range(n)]
    D=[[0]*n for _ in range(n)]
    Out=[[0]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        u=E[i][j]=E[j][i]=q.var()
        v=D[i][j]=q.var();D[j][i]=-v
        for a,b,o in [(i,j,v),(j,i,-v)]:
            s=Out[a][b]=q.var()
            q.add(-s,u);q.add(-s,o);q.add(-u,-o,s)
    # Any common blue neighbor inside (i,j) orients the opposite
    # diagonal j->i, any such neighbor outside orients it i->j.
    for i,j,h in combinations(range(n),3):
        q.add(-E[i][j],-E[j][h],D[h][i])
        q.add(-E[i][j],-E[i][h],D[j][h])
        q.add(-E[i][h],-E[j][h],D[i][j])
    if mode:
        for i in range(n):
            others=[j for j in range(n) if j!=i]
            q.cap([Out[i][j] for j in others],9)
            q.cap([Out[j][i] for j in others],9)
            if d==17:q.cap([E[i][j] for j in others],17)
            # Backward blue neighbors at any one linear cut form a red
            # clique: a blue triangle has exactly one backward edge.
            if mode==2:
                for cut in (0,8,16,24):
                    ls=[(Out[i][j] if (j-cut)%n<(i-cut)%n else Out[j][i])
                        for j in others]
                    q.cap(ls,9)
    L=R=None
    for h in range(2,11):
        l={};r={}
        for s in range(h-1,n):
            for i in range(n-s):
                j=i+s
                for V,P,old,inner in ((l,R,(i,j-1),(i+1,j)),(r,L,(i+1,j),(i,j-1))):
                    cl=[E[i][j]]
                    if h>2:cl.append(-P[inner])
                    if h<10:
                        v=V[i,j]=q.var();cl.append(v)
                        if old in V:q.add(-V[old],v)
                    q.add(*cl)
        L,R=l,r
    alphabet=[]
    for j in range(1,n):
        # A, B, outsider seeing only earlier neighbors, outsider seeing
        # only later neighbors, in clockwise order starting after 0.
        u,v=E[0][j],D[0][j]
        row=[Out[0][j],Out[j][0]]
        for o in (-v,v):
            x=q.var();q.add(-x,-u);q.add(-x,o);q.add(u,-o,x);row.append(x)
        alphabet.append(row)
    return q,E,alphabet

def diagram(q,alphabet,entries):
    memo={};roots=[]
    for w,opts in entries:
        d=len(w);m=30-d;S={(d,m):1}
        for p in reversed(range(30)):
            for k in range(max(0,p-m),min(d,p)+1):
                j=p-k
                trans=[-1]*4
                if k<d:trans[int(w[k]=='B')]=S[k+1,j]
                if j<m:
                    for side in opts[k]:trans[2+side]=S[k,j+1]
                key=(p,*trans)
                if key not in memo:
                    if all(c==-1 for c in trans):memo[key]=-1
                    else:
                        v=memo[key]=q.var()
                        for a,c in zip(alphabet[p],trans):q.add(-v,-a,c)
                S[k,j]=memo[key]
        roots.append(S[0,0])
    q.add(*sorted(set(roots)))
    return len(memo)

def certificate(M,E):
    import math
    B={(i,j) for i,j in combinations(range(31),2) if E[i][j] in M}
    def red(i,j):return (min(i,j),max(i,j)) not in B
    # Literal definition; short-circuit each traversal on its first blue edge.
    p=(0,9,1,8,2,7,3,6,4,5);counts=[0,0]
    for z in combinations(range(31),10):
        for a,o in enumerate((p,tuple(9-i for i in p))):
            if all(red(z[i],z[j]) for i,j in zip(o,o[1:])):counts[a]+=1
    c=sum((i,j) in B and (j,k) in B and (k,l) in B and (i,l) in B
          for i,j,k,l in combinations(range(31),4))
    print('BLUE',sorted(B),'red',counts,'of',math.comb(31,10),'blue cycles',c,flush=True)
    assert counts==[0,0] and c==0

for d in (18,17):
    start=monotonic();W=rootwords(d)
    assert len(W)==(46 if d==18 else 212)
    entries=[]
    for w in W:
        opts=[[s for s in (0,1) if not forbidden(w,g,s)] for g in range(d+1)]
        entries.append((w,opts))
    print('anchor=0 degree',d,'word count',len(entries),'preparation',round(monotonic()-start,1),flush=True)
    for mode in (0,1,2):
        q,E,alpha=base(d,mode);nodes=diagram(q,alpha,entries)
        with Glucose4(bootstrap_with=q.f) as s:
            begin=monotonic();s.conf_budget(180000);ans=s.solve_limited()
            print('mode',mode,'MDD states',nodes,'CNF',q.n,len(q.f),'answer',ans,
                  'conflicts',s.accum_stats()['conflicts'],'solve sec',round(monotonic()-begin,2),flush=True)
            if ans is True:
                certificate(set(s.get_model()),E);raise SystemExit
            if ans is False:break
```
