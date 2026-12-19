```python
from itertools import combinations
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
import gzip, hashlib, subprocess, shutil
from pysat.solvers import Solver

work=Path(mkdtemp(prefix="mc4-ap8-rankwords-"))
# Project onto the red neighbours of v, deleting all other vertices.
# In clockwise order after v, a red edge between two of them is possible
# ONLY from an earlier outgoing neighbour to a later incoming neighbour.
# Fill ALL such edges red. If the remaining forced blues already contain
# AP8 in the original linear order, the whole oriented word is impossible.
# This projection depends only on the word and on the cut, not on gaps.
cpp=r'''
#include <algorithm>
#include <cstdio>
#include <cstdlib>
using namespace std;
int main(int argc,char**argv){
 FILE*f=fopen(argv[1],"wb"); if(!f)return 2;
 long long tested=0,pass=0;
 for(int q=6;q<=14;q++){
  int bycut[15]={};
  for(int h=0;h<=q;h++)for(int w=0;w<(1<<q);w++){
   tested++;
   int no=__builtin_popcount((unsigned)w);
   if(no>7||q-no>7){fputc(0,f);continue;}
   unsigned blue[15]={};
   int deg[15]={};
   // First h positions precede v in the original linear order.
   for(int a=0;a<q;a++)for(int b=a+1;b<q;b++){
    bool reversed=(a<h && h<=b);
    int i=reversed?b:a,j=reversed?a:b;
    if((w>>i&1)&&!(w>>j&1)){deg[i]++;deg[j]++;}
    else{blue[i]|=1u<<j;blue[j]|=1u<<i;}
   }
   int deficit=14-q;
   for(int i=0;i<q;i++)deficit+=max(0,q-11-deg[i]);
   if(deficit>8){fputc(0,f);continue;}
   // Enumerate the AP8 walk a,h,b,g,c,f,d,e via shrinking open intervals.
   bool bad=false;
   for(int a=0;a+7<q&&!bad;a++)for(int z=a+7;z<q&&!bad;z++){
    if(!(blue[a]>>z&1))continue;
    for(int b=a+1;b+5<z&&!bad;b++)if(blue[z]>>b&1)
     for(int y=b+5;y<z&&!bad;y++)if(blue[b]>>y&1)
      for(int c=b+1;c+3<y&&!bad;c++)if(blue[y]>>c&1)
       for(int x=c+3;x<y&&!bad;x++)if(blue[c]>>x&1){
        unsigned inner=((1u<<x)-1)^((1u<<(c+1))-1);
        unsigned ds=inner&blue[x];
        while(ds){
         int d=__builtin_ctz(ds);ds&=ds-1;
         if(blue[d]&inner&~((1u<<(d+1))-1)){bad=true;break;}
        }
       }
   }
   fputc(!bad,f);if(!bad){bycut[h]++;pass++;}
  }
  printf("degree %d accepted by cut:",q);
  for(int h=0;h<=q;h++)printf(" %d",bycut[h]);puts("");
 }
 fclose(f);printf("tested %lld, accepted %lld\n",tested,pass);
}
'''
cc=shutil.which("c++") or shutil.which("g++")
(work/"words.cc").write_text(cpp)
subprocess.run([cc,"-O3","-std=c++17",str(work/"words.cc"),"-o",str(work/"words")],check=True)
subprocess.run([str(work/"words"),str(work/"words.bin")],check=True)
raw=(work/"words.bin").read_bytes()
print("table SHA256",hashlib.sha256(raw).hexdigest(),"artifacts",work,flush=True)

# Shared abstract ROBDD node numbers. Level k tests orientation of the
# kth red neighbour in linear order (least-significant word bit first).
nodes=[]; intern={}; roots={}
def reduce_table(k,bs):
    if not any(bs):return 0
    if all(bs):return 1
    a,b=reduce_table(k+1,bs[::2]),reduce_table(k+1,bs[1::2])
    if a==b:return a
    key=(k,a,b)
    if key not in intern:
        intern[key]=2+len(nodes);nodes.append(key)
    return intern[key]
off=0
for q in range(6,15):
    for h in range(q+1):
        m=1<<q
        roots[q,h]=reduce_table(0,raw[off:off+m])
        off+=m
assert off==len(raw)
print("shared abstract BDD nodes:",len(nodes),flush=True)

V=range(1,26)
pairs=list(combinations(V,2))
def build(p):
    C=[[1]];n=1;T=1
    def var():
        nonlocal n
        n+=1
        return n
    def add(*xs):
        if T not in xs:C.append([x for x in xs if x!=-T])
    def AND(*xs):
        a=list(dict.fromkeys(x for x in xs if x!=T))
        if -T in a or any(-x in a for x in a):return -T
        if not a:return T
        if len(a)==1:return a[0]
        z=var()
        for x in a:add(-z,x)
        add(z,*[-x for x in a])
        return z
    def OR(*xs):return -AND(*[-x for x in xs])
    def scan(xs,k):
        a=[T]+[-T]*k;out=[a]
        for x in xs:
            a=[T]+[OR(a[i],AND(x,a[i-1])) for i in range(1,k+1)]
            for i in range(2,k+1):add(-a[i],a[i-1])
            out.append(a)
        return out
    def total(xs,k,exact=True):
        if len(xs)==1:return xs
        j=len(xs)//2
        a,b=total(xs[:j],k,exact),total(xs[j:],k,exact)
        t=[var() for _ in range(min(k,len(a)+len(b)))]
        for i in range(len(a)+1):
            for j in range(len(b)+1):
                d=i+j
                if 0<d<=len(t):add(-a[i-1] if i else -T,-b[j-1] if j else -T,t[d-1])
                if exact and d<len(t):add(-t[d],a[i] if i<len(a) else -T,b[j] if j<len(b) else -T)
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
        if i==1 and not(j==25 and i<p):add(-E[i,j],tail)
    ranks=((1,8),(2,8),(2,7),(3,7),(3,6),(4,6),(4,5))
    for i,j in pairs:
        if j==25 and i<p:continue
        if not any(i>=a and j-i>=b-a and 25-j>=8-b for a,b in ranks):add(-E[i,j])
    for i in range(1,25):
        x=E[i,25]
        if i<p:add(x)
        elif i==p:add(-x)
        else:
            z=D.get((6,i,24),-T);add(x,-z);add(-x,z)

    A={};side={}
    for i,j in pairs:
        s=side[i,j]=var()
        for k in range(i+1,j):add(-E[i,k],-E[k,j],s)
        for k in range(1,i):add(-E[k,i],-E[k,j],-s)
        for k in range(j+1,26):add(-E[i,k],-E[j,k],-s)
        A[i,j]=AND(E[i,j],-s);A[j,i]=AND(E[i,j],s)
        add(-E[i,j],A[i,j],A[j,i])
    for a,b,c,d in combinations(V,4):add(-E[a,b],-E[b,c],-E[c,d],-E[a,d])
    add(side[p,25])
    for i in range(1,p):add(-E[i,p])

    deficits=[];owners=[]
    for v in V:
        U=[i for i in V if i!=v]
        # Use full BDD channel at the extremes; elsewhere just impose
        # the accepted perfect-degree words through a much smaller BDD.
        deep=v in {1,p,24,25}
        pref=scan([red(v,x) if x!=v else -T for x in V],15)
        sz=pref[-1];add(sz[6]);add(-sz[15])
        deficits.extend(-z for z in sz[1:15])
        bits=[var() for _ in range(14)]
        for i in U:
            for k,b in enumerate(bits):
                if k>=i:continue
                h=pref[i-1]
                add(-A[v,i],-h[k],h[k+1],b)
                add(-A[i,v],-h[k],h[k+1],-b)
        memo={0:-T,1:T}
        def emit(z):
            if z not in memo:
                k,a,b=nodes[z-2]
                lo,hi=emit(a),emit(b)
                s=bits[k];out=memo[z]=var()
                add(-out,s,lo);add(-out,-s,hi)
                add(out,s,-lo);add(out,-s,-hi)
            return memo[z]
        for q in (range(6,15) if deep else (14,)):
            for h in range(max(0,q-(25-v)),min(v-1,q)+1):
                cut=pref[v-1]
                add(-sz[q],sz[q+1],-cut[h],cut[h+1],emit(roots[q,h]))
        for g in ({i:A[v,i] for i in U},{i:A[i,v] for i in U}):
            for i,j in combinations(U,2):add(-g[i],-g[j],-E[i,j])
            size=total(list(g.values()),8);add(-size[7])
            if v!=25:
                own=AND(size[6],g[25]);owners.append(own)
                add(-own,g.get(p,-T))
            # The max of a full side must choose its min at peel 1.
            xs=[g.get(i,-T) for i in V]
            pre=scan(xs,1);suf=scan(xs[::-1],1)
            for i,j in pairs:
                if j!=v:add(-size[6],-g[j],E[i,j],pre[i][1],suf[25-j][1])

    holes=[];active={ij:-x for ij,x in E.items()};lo,hi=1,25
    for step in range(6):
        nxt={}
        groups=([[(i,j) for i in range(lo,j)] for j in range(lo+1,hi+1)]
                if step%2==0 else [[(i,j) for j in range(hi,i,-1)] for i in range(lo,hi)])
        for group in groups:
            prev=-T
            for ij in group:
                left=AND(active[ij],prev)
                if step==5:add(-left)
                elif prev!=-T:nxt[ij]=left
                prev=OR(prev,active[ij])
            holes.append(-prev)
        active=nxt
        if step%2==0:lo+=1
        else:hi-=1
    add(-total(deficits+holes+holes,9,False)[8])
    H=total(holes,5);add(-H[4])
    cnt=total(owners,14);add(cnt[5])
    for k in range(1,5):add(-H[k-1],cnt[5+2*k])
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
    print("retained",p,*dig,flush=True)
    from collections import Counter
    active=Counter();chk=Solver(name="m22",bootstrap_with=C);k=0
    try:
        for ln in lines:
            if not ln:continue
            delete=ln.startswith("d")
            q=list(map(int,(ln[1:] if delete else ln).split()));assert q.pop()==0
            key=tuple(sorted(q))
            if delete:
                if active[key]:
                    active[key]-=1
                    if not active[key]:del active[key]
                continue
            ok,_=chk.propagate(assumptions=[-x for x in q]);assert not ok,(p,k,q)
            k+=1
            if not q or not chk.add_clause(q,no_return=False):break
            active[key]+=1
            if k%16000==0:
                chk.delete();chk=Solver(name="m22",bootstrap_with=C)
                if any(not chk.add_clause(c,no_return=False) for c in active):break
        else:raise RuntimeError("no contradiction")
    finally:chk.delete()
    print("CHECKED",p,k,*dig,flush=True)

p=2
n,C,E=build(p)
print("branch",p,n,"variables",len(C),"clauses",flush=True)
with Solver(name="g4",bootstrap_with=C,with_proof=True) as s:
    s.conf_budget(680000)
    t=monotonic();ans=s.solve_limited()
    print("result",ans,"conflicts",s.accum_stats()["conflicts"],"seconds",round(monotonic()-t,2),flush=True)
    if ans is False:prove(p,n,C,s.get_proof())
    if ans is True:
        M=set(s.get_model())
        rows=[sum(1<<(j-i-1) for j in range(i+1,26) if E[i,j] in M) for i in V]
        cert=counts(rows)
        print("MASKS",*(f"{x:x}" for x in rows),"COUNTS",cert,flush=True)
        assert cert==(12650,0,1081575,0)
        (work/"witness.txt").write_text(" ".join(f"{x:x}" for x in rows)+"\n")
```
