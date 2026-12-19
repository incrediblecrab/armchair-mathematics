```python
from itertools import combinations
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
import subprocess, shutil, hashlib, gzip
from pysat.solvers import Solver

# Enumerate necessary configurations of a full oriented neighbourhood
# containing 25. Such a neighbourhood C is a blue 7-clique containing p.
# Its owner v is red to all of C. For every x outside C+v, all its red
# neighbours in C lie on ONE side of chord vx. Inserting x in C forces
# a red neighbour in a specified rank or pair of ranks. For each possible
# side we may optimistically make every permissible x--C edge red.
# Count the blue degrees this still forces, including saturation edges.
work = Path(mkdtemp(prefix="mc4-ap8-owner-table-"))
source = r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U=unsigned;
int pc(U x){return __builtin_popcount(x);}
U bit(int i){return 1u<<(i-1);}
int main(int argc,char**argv){
 int p=atoi(argv[1]); FILE*out=fopen(argv[2],"w"); if(!out)return 2;
 int gap[8]={64,96,48,24,8,12,6,3};
 int ranks[7][2]={{1,8},{2,8},{2,7},{3,7},{3,6},{4,6},{4,5}};
 U blue[26]={},red[26]={};
 auto setedge=[](U g[],int i,int j){g[i]|=bit(j);g[j]|=bit(i);};
 for(int i=1;i<25;i++)for(int j=i+1;j<=25;j++){
  bool possible=false;
  for(auto &ab:ranks) if(i>=ab[0]&&j-i>=ab[1]-ab[0]&&25-j>=8-ab[1])possible=true;
  if(!possible&&!(j==25&&i<p))setedge(blue,i,j);
 }
 setedge(blue,p,25);
 for(int i=1;i<p;i++){setedge(red,i,25);setedge(blue,i,p);}
 long long tried=0,passed=0, hist[10]={};
 for(int a=p+1;a<=20;a++)for(int b=a+1;b<=21;b++)for(int c=b+1;c<=22;c++)
 for(int d=c+1;d<=23;d++)for(int e=d+1;e<=24;e++){
  int C[]={p,a,b,c,d,e,25};
  U mask=0; for(int i:C)mask|=bit(i);
  for(int v=p+1;v<25;v++){
   if(mask&bit(v))continue;
   tried++;
   if(blue[v]&mask)continue;
   U fixed[26];copy(blue,blue+26,fixed);
   for(int i:C)fixed[i]|=mask^bit(i);
   int alternatives[25][2],na=0;
   bool ok=true;
   for(int x=1;x<=25&&ok;x++){
    if(x==v||(mask&bit(x)))continue;
    int t=lower_bound(C,C+7,x)-C;
    int inside=0,mustBlue=0,mustRed=0;
    for(int k=0;k<7;k++){
     if(min(x,v)<C[k]&&C[k]<max(x,v))inside|=1<<k;
     if(blue[x]&bit(C[k]))mustBlue|=1<<k;
     if(red[x]&bit(C[k]))mustRed|=1<<k;
    }
    int choices[2],nc=0;
    for(int side:{inside,127^inside}){
     int r=side&~mustBlue;
     if((r&gap[t])&&!(mustRed&~r))choices[nc++]=127^r;
    }
    if(!nc){ok=false;break;}
    int mandatory=choices[0]&(nc==2?choices[1]:127);
    for(int k=0;k<7;k++)if(mandatory>>k&1)setedge(fixed,x,C[k]);
    if(nc==2){
     alternatives[na][0]=choices[0]&~mandatory;
     alternatives[na++][1]=choices[1]&~mandatory;
    }
   }
   if(!ok)continue;
   // For any subset of the seven clique vertices, each x contributes
   // at least the cheaper of its two remaining alternatives to it.
   int off=0,cap[7];
   for(int x=1;x<=25;x++)if(!(mask&bit(x)))off+=max(0,pc(fixed[x])-10);
   for(int k=0;k<7;k++)cap[k]=10-pc(fixed[C[k]]);
   int lower=off;
   for(int S=1;S<128&&lower<=8;S++){
    int cost=off;
    for(int k=0;k<7;k++)if(S>>k&1)cost-=cap[k];
    for(int h=0;h<na;h++)cost+=min(pc(S&alternatives[h][0]),pc(S&alternatives[h][1]));
    lower=max(lower,cost);
   }
   if(lower>8)continue;
   hist[lower]++; passed++;
   fprintf(out,"%d %d %d %d %d %d %d\n",v,a,b,c,d,e,lower);
  }
 }
 fclose(out); printf("p=%d tested=%lld retained=%lld min-deficit histogram:",p,tried,passed);
 for(int k=0;k<=8;k++)printf(" %lld",hist[k]); puts(""); return 0;
}
'''
cc = shutil.which("c++") or shutil.which("g++")
assert cc, "C++ compiler needed for exhaustive table precomputation"
(work/"table.cc").write_text(source)
subprocess.run([cc,"-O3","-std=c++17",str(work/"table.cc"),"-o",str(work/"table")],check=True)
V=range(1,26)
pairs=list(combinations(V,2))

def build(p,table):
    C=[[1]]; n=1; T=1
    def var():
        nonlocal n
        n+=1
        return n
    def add(*xs):
        if T not in xs: C.append([x for x in xs if x!=-T])
    def AND(*xs):
        s=list(dict.fromkeys(x for x in xs if x!=T))
        if -T in s or any(-x in s for x in s): return -T
        if not s: return T
        if len(s)==1: return s[0]
        z=var()
        for x in s: add(-z,x)
        add(z,*[-x for x in s])
        return z
    def OR(*xs): return -AND(*[-x for x in xs])
    def unary(xs,cap,exact=True):
        if len(xs)==1:return xs
        h=len(xs)//2
        a,b=unary(xs[:h],cap,exact),unary(xs[h:],cap,exact)
        t=[var() for _ in range(min(cap,len(a)+len(b)))]
        for i in range(len(a)+1):
            for j in range(len(b)+1):
                k=i+j
                if 0<k<=len(t):add(-a[i-1] if i else -T,-b[j-1] if j else -T,t[k-1])
                if exact and k<len(t):add(-t[k],a[i] if i<len(a) else -T,b[j] if j<len(b) else -T)
        for lo,hi in zip(t,t[1:]):add(-hi,lo)
        return t
    E={q:var() for q in pairs}
    def red(i,j):return E[min(i,j),max(i,j)]
    D={}
    for m in range(2,8):
        for d in range(m-1,25):
            for i in range(1,26-d):
                j=i+d
                old=D.get((m,i,j-1) if m%2==0 else (m,i+1,j),-T)
                sub=T if m==2 else D[m-1,i+1,j] if m%2==0 else D[m-1,i,j-1]
                z=D[m,i,j]=OR(old,AND(-E[i,j],sub))
                if m>=4:add(-z,D[m-2,i,j])
    for i,j in pairs:
        tail=D.get((7,i+1,j),-T)
        add(E[i,j],-tail)
        if i==1 and not (j==25 and i<p):add(-E[i,j],tail)
    for i in range(1,25):
        x=E[i,25]
        if i<p:add(x)
        elif i==p:add(-x)
        else:
            h=D.get((6,i,24),-T);add(-x,h);add(x,-h)
    ranks=((1,8),(2,8),(2,7),(3,7),(3,6),(4,6),(4,5))
    for i,j in pairs:
        if j==25 and i<p:continue
        if not any(i>=a and j-i>=b-a and 25-j>=8-b for a,b in ranks):add(-E[i,j])

    side={}; A={}
    for i,j in pairs:
        z=side[i,j]=var()
        for k in range(i+1,j):add(-E[i,k],-E[k,j],z)
        for k in range(1,i):add(-E[k,i],-E[k,j],-z)
        for k in range(j+1,26):add(-E[i,k],-E[j,k],-z)
        A[i,j]=AND(E[i,j],-z); A[j,i]=AND(E[i,j],z)
        add(-E[i,j],A[i,j],A[j,i])
    for a,b,c,d in combinations(V,4):add(-E[a,b],-E[b,c],-E[c,d],-E[a,d])
    add(side[p,25])
    for i in range(1,p):add(-E[i,p])

    # Share a 5-clique variable between all its possible owners.
    # Only implications from a chosen alternative are required.
    data=[[] for _ in range(26)]; distinct={}
    with table.open() as f:
        for line in f:
            v,a,b,c,d,e,cost=map(int,line.split())
            q=(a,b,c,d,e)
            if q not in distinct:
                z=distinct[q]=var()
                cl=(p,)+q+(25,)
                for i,j in combinations(cl,2):add(-z,-E[i,j])
            data[v].append(q)
    print("distinct centre-fives",len(distinct),"owner counts",
          [len(data[v]) for v in range(p+1,25)],flush=True)
    deficit=[]; owners=[]
    for v in V:
        U=[i for i in V if i!=v]
        for g in ({i:A[v,i] for i in U},{i:A[i,v] for i in U}):
            for i,j in combinations(U,2):add(-g[i],-g[j],-E[i,j])
            sz=unary(list(g.values()),8);add(-sz[7])
            deficit.extend(-x for x in sz[:7])
            if v==25:continue
            owner=AND(sz[6],g[25]);owners.append(owner)
            add(-owner,g.get(p,-T))
            if not data[v]:add(-owner);continue
            # A reduced ordered decision diagram accepts exactly the
            # retained five-subsets. owner implies those five g bits.
            domain=[i for i in range(p+1,25) if i!=v]
            memo={}
            def trie(t,seq):
                if not seq:return -T
                if seq==[()]:return AND(*[-g[j] for j in domain[t:]])
                j=domain[t]
                yes=[];no=[]
                for q in seq:
                    if q and q[0]==j:yes.append(q[1:])
                    else:no.append(q)
                lo,hi=trie(t+1,no),trie(t+1,yes)
                key=(j,lo,hi)
                if key not in memo:memo[key]=OR(AND(-g[j],lo),AND(g[j],hi))
                return memo[key]
            add(-owner,trie(0,data[v]))
            # Extra disjunction in graph-edge variables common to both
            # oriented sides. Keep the table BDD as the exact membership test.
            add(-owner,*[distinct[q] for q in data[v]])
    holes=[]; active={q:-x for q,x in E.items()}
    lo,hi=1,25
    for step in range(6):
        nxt={}
        groups=([[(i,j) for i in range(lo,j)] for j in range(lo+1,hi+1)]
                if step%2==0 else [[(i,j) for j in range(hi,i,-1)] for i in range(lo,hi)])
        for group in groups:
            anyprev=-T
            for ij in group:
                left=AND(active[ij],anyprev)
                if step==5:add(-left)
                elif anyprev!=-T:nxt[ij]=left
                anyprev=OR(anyprev,active[ij])
            holes.append(-anyprev)
        active=nxt
        if step%2==0:lo+=1
        else:hi-=1
    add(-unary(deficit+holes+holes,9,False)[8])
    # d_red(25)-owners distinct deficits away from 25, plus 14-d_red(25)
    # at 25 itself, so there must be at least 6+2*holes owners.
    H=unary(holes,5);add(-H[4])
    num=unary(owners,14);add(num[5])
    for k in range(1,5):add(-H[k-1],num[5+2*k])
    return n,C,E

def counts(rows):
    R=[[0]*26 for _ in range(26)]
    for i,x in enumerate(rows,1):
        for j in range(i+1,26):R[i][j]=R[j][i]=(x>>(j-i-1))&1
    n4=nr=n8=nb=0
    for a,b,c,d in combinations(V,4):
        n4+=1;nr+=R[a][b]&R[b][c]&R[c][d]&R[d][a]
    for a,b,c,d,e,f,g,h in combinations(V,8):
        n8+=1;nb+=not(R[a][h]|R[h][b]|R[b][g]|R[g][c]|R[c][f]|R[f][d]|R[d][e])
    return n4,nr,n8,nb

def prove(p,n,C,lines):
    dig=[]
    for ext,seq in [("cnf",(f"p cnf {n} {len(C)}" if c is None else " ".join(map(str,c))+" 0"
                            for c in [None]+C)),("drup",lines)]:
        h=hashlib.sha256()
        with gzip.open(work/f"p{p}.{ext}.gz","wb",compresslevel=1) as f:
            for l in seq:
                d=(l+"\n").encode();f.write(d);h.update(d)
        dig.append(h.hexdigest())
    with Solver(name="m22") as s:
        k=0
        if not any(not s.add_clause(c,no_return=False) for c in C):
            for line in lines:
                if not line or line.startswith("d"):continue
                q=list(map(int,line.split()));assert q.pop()==0
                ok,_=s.propagate(assumptions=[-x for x in q]);assert not ok,(p,k,q)
                k+=1
                if not q or not s.add_clause(q,no_return=False):break
            else:raise RuntimeError("no contradiction")
    print("CHECKED",p,k,*dig,flush=True)

print("Artifacts:",work,flush=True)
start=monotonic()
for p in (2,1):
    table=work/f"p{p}.table"
    subprocess.run([str(work/"table"),str(p),str(table)],check=True)
    print("table SHA256",hashlib.sha256(table.read_bytes()).hexdigest(),flush=True)
for p in (2,1):
    if monotonic()-start>175:break
    table=work/f"p{p}.table"
    # If the table is huge, avoid overwhelming the solver with an
    # uncompressed redundant clique disjunction; report its size instead.
    if table.stat().st_size>1100000:
        print("p",p,"large table:",table.stat().st_size,"bytes; no SAT claim",flush=True)
        continue
    n,C,E=build(p,table)
    print("branch",p,n,"variables",len(C),"clauses",flush=True)
    with Solver(name="g4",bootstrap_with=C,with_proof=True) as s:
        s.conf_budget(380000)
        t=monotonic();ans=s.solve_limited()
        print("p",p,ans,"conflicts",s.accum_stats()["conflicts"],"seconds",round(monotonic()-t,2),flush=True)
        if ans is False:prove(p,n,C,s.get_proof())
        if ans is True:
            M=set(s.get_model())
            rows=[sum(1<<(j-i-1) for j in range(i+1,26) if E[i,j] in M) for i in V]
            cert=counts(rows)
            print("MASKS",*(f"{x:x}" for x in rows),"COUNTS",cert,flush=True)
            assert cert==(12650,0,1081575,0)
            (work/"witness.txt").write_text(" ".join(f"{x:x}" for x in rows)+"\n")
            break
```
