```python
# Extend the common-cost search from finitely many types to a continuum.
# v is linear between eighths. Independently round each real input bias to
# its two neighboring eighths, preserving its mean. Multiaffinity gives
# E q(P)=q(p); independence of P_i and partial_i q(P) gives
# |partial_i q(p)| v(p_i) <= E[|partial_i q(P)| v(P_i)].
# Thus the upper concave hull of ALL grid (output, slope) points bounds the
# slope at every real input assignment, including after selector mixtures.
# At grid endpoints 0,1 the potential is zero, so these rows are exactly
# restrictions already in the smaller-arity catalogue. Test the hull against
# sqrt(D)*v throughout each candidate output interval, not just at eighths.
import subprocess, tempfile
from pathlib import Path
from fractions import Fraction as F

src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
struct Group {
 int n,N; U full,c[6]{},sw[5]{};
 Group(int n):n(n),N(1<<n),full(N==64?~U(0):(U(1)<<N)-1) {
   for(int x=0;x<N;x++)for(int i=0;i<n;i++)if(x>>i&1)c[i]|=U(1)<<x;
   for(int i=0;i+1<n;i++)sw[i]=c[i]&~c[i+1];
 }
 vector<U> orbit(U g) const {
   vector<U> a{g}; unordered_set<U> seen{g};
   auto add=[&](U x){if(seen.insert(x).second)a.push_back(x);};
   for(size_t k=0;k<a.size();k++){
     U t=a[k],lo=full^c[0];
     add(t^full);add(((t&lo)<<1)|((t>>1)&lo));
     for(int i=0;i+1<n;i++){int j=1<<i;U z=(t^(t>>j))&sw[i];add(t^z^(z<<j));}
   }
   return a;
 }
 string key(U m) const {
   int a[64];
   for(int x=0;x<N;x++)a[x]=(m>>x)&1;
   for(int k=1;k<N;k*=2)for(int x=0;x<N;x++)if(!(x&k)){
     int u=a[x],v=a[x+k];a[x]=u+v;a[x+k]=u-v;
   }
   string s;for(int x=0;x<N;x++)if(__builtin_popcount(x)==3)s+=char(a[x]);
   return s;
 }
};
vector<U> catalog(){
 vector<U> G{0,1};
 for(int n=1;n<6;n++){
   Group A(n),B(n+1); unordered_map<string,vector<U>> bins;
   for(U g:G)for(U h:A.orbit(g))bins[A.key(h)].push_back(h);
   unordered_set<U> cand;
   for(U g:G)for(U h:bins[A.key(g)])cand.insert(g|(h<<(1<<n)));
   G.clear();
   while(!cand.empty()){
     auto a=B.orbit(*cand.begin());
     G.push_back(*min_element(a.begin(),a.end()));
     for(U h:a)cand.erase(h);
   }
 }
 return G;
}
struct Point{int pot[6],base[6];};
vector<Point> geom[7];
int pot[]={0,55,79,94,100,94,79,55,0};
int best[4][257]{};
int main(){
 auto G=catalog();if(G.size()!=578)return 1;
 for(U f:G){
   vector<int> I;
   for(int i=0;i<6;i++)for(int x=0;x<64;x++)
     if(((f>>x)^(f>>(x^(1<<i))))&1){I.push_back(i);break;}
   int n=I.size();if(!n)continue;
   int N=1,den=1,k=1;
   for(int i=0;i<n;i++){N*=7;if(i)den*=8;}
   vector<int>Q(max(N,1<<n)),H(Q.size());
   int wal[64];
   for(int x=0;x<(1<<n);x++){
     int y=0;for(int i=0;i<n;i++)if(x>>i&1)y|=1<<I[i];
     wal[x]=Q[x]=(f>>y)&1;
   }
   for(int h=1;h<(1<<n);h*=2)for(int x=0;x<(1<<n);x++)if(!(x&h)){
     int a=wal[x],b=wal[x+h];wal[x]=a+b;wal[x+h]=a-b;
   }
   int d=0;for(int x=0;x<(1<<n);x++)if(wal[x])d=max(d,__builtin_popcount(x));
   if(d>3)return 2;
   if(geom[n].empty()){
     geom[n].resize(N);
     for(int r=0;r<N;r++)for(int i=0,l=1;i<n;i++,l*=7){
       int b=r/l%7;geom[n][r].pot[i]=pot[b+1];geom[n][r].base[i]=r-b*l;
     }
   }
   for(int i=0;i<n;i++){
     for(int b=0;b<(1<<(n-i-1));b++)for(int j=0;j<k;j++){
       int x=Q[2*b*k+j],y=Q[(2*b+1)*k+j];
       for(int a=1;a<8;a++)H[(b*7+a-1)*k+j]=8*x+a*(y-x);
     }
     Q.swap(H);k*=7;
   }
   for(int r=0;r<N;r++){
     auto &p=geom[n][r];int q=min(Q[r],8*den-Q[r])*512;
     if(q%(8*den))return 3;
     q/=8*den;
     int s=0;
     for(int i=0,h=1;i<n;i++,h*=7){
       int v=abs(Q[p.base[i]+h]-Q[p.base[i]])*64;
       if(v%den)return 4;
       s+=(v/den)*p.pot[i];
     }
     best[d][q]=max(best[d][q],s);
   }
 }
 for(int d=1;d<=3;d++)for(int q=0;q<=256;q++)
   if(best[d][q])printf("%d %d %d\n",d,q,best[d][q]);
}
'''
with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    (path/"hull.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(path/"hull.cpp"),"-o",str(path/"hull")],check=True)
    rows=[tuple(map(int,l.split())) for l in subprocess.check_output([str(path/"hull")],text=True).splitlines()]

def interp(pts,x):
    for (a,y),(b,z) in zip(pts,pts[1:]):
        if a<=x<=b: return y+(z-y)*F(x-a,b-a)
    raise AssertionError(x)

V=list(zip(range(0,257,64),(0,55,79,94,100)))
for D in (2,3):
    ps={0:0}
    for d,q,s in rows:
        if d<=D: ps[q]=max(ps.get(q,0),s)
    # Symmetry and mixing complementary outputs flatten the hull after its maximum.
    ps[256]=max(ps.values())
    H=[]
    for x,s in sorted(ps.items()):
        y=F(s,64)
        while len(H)>=2:
            (a,b),(c,e)=H[-2:]
            if (e-b)*(x-c)>(y-e)*(c-a): break
            H.pop()
        H.append((x,y))
    print("degree",D,"exact hull (q on /512, slope):",H)
    def worst(left):
        # Ratio of two affine functions has no strict interior maximum.
        knots={F(left),F(256)}|{F(x) for pts in (V,H) for x,y in pts if left<x<256}
        return max((interp(H,x)**2/(D*interp(V,x)**2),x) for x in knots)
    for left in (64,48,32,24,16,8,4,1):
        a,x=worst(left)
        print("  window start",F(left,512),"max squared ratio",a,"at",x/512,"excluded",a<=1)
    lo,hi=0,64*2**20
    if worst(F(hi,2**20))[0]<=1:
        while hi-lo>1:
            mid=(hi+lo)//2
            if worst(F(mid,2**20))[0]<=1: hi=mid
            else: lo=mid
        print("  certified continuous output window [a,1-a], a =",F(hi,512*2**20))
```
