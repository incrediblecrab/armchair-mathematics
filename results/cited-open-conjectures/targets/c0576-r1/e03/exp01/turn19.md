```python
from itertools import combinations, permutations
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from shutil import which

# Finish the unbounded skew two-heavy-line slice a=m+n+2. No Hodge-index
# pruning is needed. Let R be the residual heights after subtracting
# m*h_A+n*h_B. All residual heights are 0,1,2. For a fixed marked support,
# P=(m-dB)(n-dA)+N-dA*dB. Test just the following frontier:
#
# (i) If both factors are positive, fix n and increase m to the last
#     integer with P<0. Adding h_A is nef and cannot destroy bigness.
# (ii) If n<=dA, fix n and test m*=max(6(n+2)+1,N+1,dB+1).
#     Increasing m to m* does not increase P. To descend from m>m*,
#     first note that the SAME residual array is nef at m*-1:
#     in [empty,E] remove the excess mass from A; in [p,E] use A-p
#     if p in A, otherwise the unique plane containing A and p, minus p.
#     Each such set has mass >=m and at most three elements. Retain
#     min(w_q,n+2) on each, protecting every fixed demand. In the
#     local plane inequalities not involving A, a star costs <=3(n+2);
#     on a line skew to A its entire pencil costs <=6(n+2). All
#     other slack inequalities either stay fixed or get easier.
#     V is affine in m; V(m*-1)>=0 and V(m)>0 imply V(m*)>0.
#     If the P slope is negative, P(m*)<=N-m*<0; otherwise P is
#     constant. Interchange A,B for the other unbounded strip.
E=255
pts=[1<<i for i in range(8)]
pairs=[17,34,68,136]
L=[x for x in range(256) if x.bit_count()==2]
Q=[x|y for x,y in combinations(pairs,2) if x|y!=85]
H=sorted(Q+[h for h in range(256) if h.bit_count()==3 and all(h&q!=h for q in Q)])
I={l:{h for h in H if l&h==l} for l in L}
J={h:{l for l in L if h&l==l} for h in H}
G=[]
for pi in permutations(range(4)):
    if {pi[0],pi[2]}!={0,2}:continue
    for fl in range(16):
        g=[0]*256
        for s in range(1,256):
            i=(s&-s).bit_length()-1
            g[s]=g[s&(s-1)]|1<<(pi[i%4]+4*((i//4)^((fl>>(i%4))&1))))
        G.append(g)
anchors=[(i,j) for i,j in combinations(L,2) if not I[i]&I[j]
         and (i,j)==min(tuple(sorted((g[i],g[j]))) for g in G)]

def subsets(xs):
    a=[()]
    for x in xs:a += [s+(x,) for s in a]
    return a

def frontier(da,db,N):
    out=set()
    P=lambda m,n:m*n-m*da-n*db+N
    for n in range(2,da+1):
        m=max(6*(n+2)+1,N+1,db+1)
        if P(m,n)<0:out.add((m,n))
    for m in range(2,db+1):
        n=max(6*(m+2)+1,N+1,da+1)
        if P(m,n)<0:out.add((m,n))
    B=da*db-N-1
    for n in range(max(2,da+1),da+B+1):
        m=db+B//(n-da)
        if m>=max(2,db+1):
            assert P(m,n)<0<=P(m+1,n)
            out.add((m,n))
    return sorted(out)

stats=Counter()
jobs=[]
def generate(A,B):
    aa=[A,*sorted(I[A])];bb=[B,*sorted(I[B])]
    non=set(L+H)-set(aa+bb)
    ban={x:set() for x in aa+bb}
    for f in aa:
        for g in bb:
            u=f&g
            if u.bit_count()>1:continue
            for z in non:
                if z&f==u and z&g==u:ban[f].add(z);ban[g].add(z)
    force={l:{l}|I[l] for l in L if l not in (A,B)}
    rest=set(H)-I[A]-I[B]
    conflict={l:{j for j in force if j!=l and I[l]&I[j]&rest} for l in force}
    neither={l for l in force if not I[l]&(I[A]|I[B])}
    for l in neither:conflict[l]|=neither-{l}
    for ea in subsets(aa[1:]):
        for eb in subsets(bb[1:]):
            forced={f&g for f in ea for g in eb}
            if any(l.bit_count()!=2 for l in forced):continue
            marked=set(ea+eb)
            forbid=set().union(*(ban[h] for h in marked))
            pool={l for l,r in force.items() if not r&forbid and r&(I[A]|I[B])<=marked}
            if not forced<=pool or any(conflict[l]&forced for l in forced):continue
            pool-=forced|set().union(*(conflict[l] for l in forced))
            def visit(S,pool):
                da=len(ea)+sum(not I[l]&I[A] for l in S)
                db=len(eb)+sum(not I[l]&I[B] for l in S)
                N=len(S)
                stats["supports"]+=1
                fr=frontier(da,db,N)
                if fr:stats["supports with a negative parameter"]+=1
                for m,n in fr:
                    jobs.append((A,B,m,n,m*n-m*da-n*db+N,
                                 sum(1<<L.index(l) for l in S),
                                 sum(1<<H.index(h) for h in marked)))
                while pool:
                    l=pool.pop();visit(S|{l},pool-conflict[l])
            visit(forced,pool)
for A,B in anchors:generate(A,B)
assert stats["supports"]==3331
print("support counts",dict(stats),"frontier tests",len(jobs),
      "largest tested a",max(m+n+2 for _,_,m,n,*r in jobs),flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
using Z=array<int,256>;
vector<int> pt,L,H,J[256],I[256],F[256],inner;
int bc(int s){return __builtin_popcount((unsigned)s);}
bool sub(int x,int y){return (x&y)==x;}
int C(int x){return x*(x-1)/2;}
int T(int x){return x*(x-1)*(x-2)/6;}
int a,A,B,m,n,target;
long long failclose=0,failvol=0,faillp=0,hit=0;
bool close(Z&s,const Z&cap){
 bool more;
 do{
  more=false;
  for(int h:H){
   int v=s[h];
   for(int p:pt)if(p&h){
    int w=0;for(int q:pt)if(q!=p&&(q&h))w+=s[p|q];v=max(v,w);}
   if(bc(h)==4)for(int l:J[h])v=max(v,s[l]+s[h^l]);
   if(v>cap[h])return false;more|=v>s[h];s[h]=v;
  }
  for(int l:L){int k=I[l].size(),v=-a;for(int h:I[l])v+=s[h];
   if(v>(k-1)*s[l]){
    s[l]=(v+k-2)/(k-1);if(s[l]>cap[l])return false;more=true;}}
 }while(more);return true;
}
pair<int,int> vp(const Z&s){
 int v=a*a*a,p=T(a-1);for(int h:H){int c=s[h];v-=c*c*c;p-=T(c);}
 for(int l:L){int b=s[l],k=I[l].size(),d=a+(k-1)*b;for(int h:I[l])d-=s[h];
  v+=(k-1)*b*b*b-3*d*b*b;p+=(k-1)*T(b)+(1-d)*C(b);}
 return {v,p};
}
bool top(const Z&s,int u){
 vector<int> ps,f;for(int p:pt)if(p!=u)ps.push_back(p);
 for(int t:F[u])if(s[t])f.push_back(t);
 int r=ps.size(),n=r+f.size(),bas[8];long long d[9][80]={},den=1;
 for(int i=0;i<r;i++){for(int j=0;j<(int)f.size();j++)d[i][j]=(ps[i]&f[j])!=0;
  bas[i]=f.size()+i;d[i][bas[i]]=d[i][n]=1;}
 for(int j=0;j<(int)f.size();j++)d[r][j]=-s[f[j]];
 while(d[r][n]<=den*a){
  int j=0;while(j<n&&d[r][j]>=0)j++;if(j==n)return true;int b=-1;
  for(int i=0;i<r;i++)if(d[i][j]>0&&(b<0||d[i][n]*d[b][j]<d[b][n]*d[i][j]||
   (d[i][n]*d[b][j]==d[b][n]*d[i][j]&&bas[i]<bas[b])))b=i;
  assert(b>=0);long long pivot=d[b][j];
  for(int i=0;i<=r;i++)if(i!=b){long long x=d[i][j];
   for(int k=0;k<=n;k++){long long t=pivot*d[i][k]-x*d[b][k];assert(t%den==0);d[i][k]=t/den;}}
  den=pivot;bas[b]=j;}
 long long obj=0;Z load{};
 for(int i=0;i<r;i++)if(bas[i]<(int)f.size()){
  assert(d[i][n]>=0);
  int t=f[bas[i]];obj+=d[i][n]*s[t];
  for(int p:ps)if(p&t)load[p]+=d[i][n];}
 assert(obj==d[r][n]&&obj>den*a);for(int p:ps)assert(load[p]<=den);
 return false;
}
void test(Z s,Z cap){
 if(!close(s,cap)){failclose++;return;}
 auto [v,p]=vp(s);assert(p==target&&p<0);
 if(v<=0){failvol++;return;}
 for(int u:{0,1,2,4,8,16,32,64,128})if(!top(s,u)){faillp++;return;}
 if(none_of(inner.begin(),inner.end(),[&](int h){return s[h]>0;})){
  for(int h:inner)if(cap[h]){Z t=s;t[h]=1;test(t,cap);cap[h]=0;}return;}
 hit++;if(hit<=3){
  cout<<"HIT "<<a<<" "<<v<<" "<<p<<" "<<A<<" "<<B;
  for(int f:F[0])if(s[f])cout<<" "<<f<<":"<<s[f];cout<<endl;}
}
int main(){
 for(int p=1;p<256;p*=2)pt.push_back(p);
 for(int x:{17,34,68,136})for(int y:{17,34,68,136})if(x<y&&(x|y)!=85)H.push_back(x|y);
 for(int t=1;t<256;t++){
  if(bc(t)==2)L.push_back(t);
  if(bc(t)==3&&none_of(H.begin(),H.end(),[&](int h){return sub(t,h);}))H.push_back(t);}
 sort(H.begin(),H.end());
 for(int h:H){if(sub(h,85))inner.push_back(h);for(int l:L)if(sub(l,h)){I[l].push_back(h);J[h].push_back(l);}}
 for(int u:{0,1,2,4,8,16,32,64,128}){
  for(int l:L)if(sub(u,l))F[u].push_back(l);for(int h:H)if(sub(u,h))F[u].push_back(h);}
 unsigned long long S,M;
 while(cin>>A>>B>>m>>n>>target>>S>>M){
  a=m+n+2;Z s{},cap{};
  for(int i=0;i<(int)L.size();i++){int l=L[i];
   if(l==A)s[l]=cap[l]=m;else if(l==B)s[l]=cap[l]=n;
   else if((S>>i)&1)s[l]=cap[l]=2;else cap[l]=1;}
  for(int i=0;i<(int)H.size();i++){int h=H[i],base=m*sub(A,h)+n*sub(B,h);
   if((M>>i)&1){assert(base);s[h]=cap[h]=base+2;}
   else{s[h]=base;cap[h]=base+(base?1:2);}}
  test(s,cap);
 }
 cout<<"rejections: closure "<<failclose<<" volume "<<failvol<<" exact interval dual "<<faillp
     <<"; nef big hits inside X "<<hit<<endl;
}
'''
with TemporaryDirectory() as td:
    path=Path(td)/"test.cpp";exe=Path(td)/"test"
    path.write_text(src)
    run([which("g++") or "clang++","-std=c++17","-O3",str(path),"-o",str(exe)],
        check=True,capture_output=True)
    ans=run([str(exe)],input="".join(" ".join(map(str,j))+"\n" for j in jobs),
            capture_output=True,text=True)
    print(ans.stdout,flush=True)
    assert ans.returncode==0,ans.stderr
```
