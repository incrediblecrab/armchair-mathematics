```python
import os, shutil, subprocess, tempfile
from pathlib import Path

# Delta=7. Write Z for the four unused vertices of an anchored witness.
# If l=39-|E(complement)| then
#   l = (# extra path chords in G+e) + |F[Z]| + sum_Z(7-d_F(z)).
# Thus l<=2, every unused vertex has degree >=5 in F, and at most three
# vertices of a fixed G-clique can be path vertices (K4 needs >=3 chords).
#
# Anchor first at any F-edge incident to a degree-7 vertex v. It cannot
# be a center. At most 4 path chords and the marked edge touch v, so >=2
# of its F-neighbors are unused, at least one of degree >=6. Re-anchor
# at that high-high edge. BOTH endpoints are now path vertices. All
# original centers B have F-neighbors only in Z, hence degree <=4 and
# cannot be unused in ANY repair. W=Z union P has just ten vertices.
#
# Each z has b_z<=3 neighbors in B in F: repair an incident F-edge
# inside W. Those b_z vertices must all be on the new path. If there is
# no such edge, repair an edge to B instead: b_z-1=d_F(z)-1>=4 would
# have to be on the path. This bounds s by 12 without guessing s.
src = r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <vector>
#include <cstdint>
using namespace std;
using M=uint64_t;
int pc(int x){return __builtin_popcount((unsigned)x);}
int lo(int x){return __builtin_ctz((unsigned)x);}
int A[10],d[10],b[4],defi[4],row[4],prevrow[4],anchor,slack;
int pr[6][2], chord[10][2], zpat[4], pc4[1024];
vector<int> choices[4],four[1024];
M edgebit[10][10],known[1024];
int stamp[1024],clockid;
long long templates[3],passed[3],profiles[3],freehosts[3],hits[3];
void link(int u,int v){ A[u]|=1<<v; A[v]|=1<<u; }
M possible(int T){
    if(stamp[T]==clockid) return known[T];
    stamp[T]=clockid; known[T]=0;
    int loss=0,left=T;
    while(left){
        int i=lo(left); left&=left-1;
        loss+=7-d[i]+pc(A[i]&left);
        if(loss>slack) return 0;
    }
    int R=1023^T, sum=0,mx=0;
    for(int z=0;z<4;z++) if(R>>z&1){sum+=b[z];mx=max(mx,b[z]);}
    int deg[10]={},active=0,over=0;
    for(int u=R;u;u&=u-1){
        int i=lo(u); deg[i]=pc(A[i]&R)+(i<4?b[i]:0);
        active+=(deg[i]>0);
        if(deg[i]>=6) return 0;
        if(deg[i]==5) over|=1<<i;
    }
    if(pc(over)>2) return 0;
    M ok=0;
    for(int U=R;U;U&=U-1){
        int u=lo(U);
        for(int V=A[u]&(U-1)&R;V;V&=V-1){
            int v=lo(V);
            if(over & ~((1<<v)|(1<<u))) continue;
            // All six path vertices are nonisolates in the repaired
            // complement on V\T: complement(P6) has min degree 3
            // and at most two of its edges can be absent.
            int w=6-active+(deg[u]==1)+(deg[v]==1);
            if(w<mx || w>sum || w>3 || (w==0 && sum)) continue;
            // New path contains w original centers, with exactly sum
            // incident residual complement edges and no edges among them.
            // Each has residual degree >= 3-(slack-loss).
            if(w*(3-(slack-loss))>sum) continue;
            if(w==3 && slack==loss) continue;
            ok|=edgebit[u][v];
        }
    }
    return known[T]=ok;
}
bool projection(){
    ++clockid;
    int H=0;
    for(int i=0;i<10;i++) if(d[i]>=5) H|=1<<i;
    M covered=0;
    for(int u=0;u<10;u++) for(int vs=A[u]&~((2<<u)-1);vs;vs&=vs-1){
        int v=lo(vs); M e=edgebit[u][v];
        if(!(covered&e)){
            for(int t:four[H&~((1<<u)|(1<<v))]){
                covered|=possible(t);
                if(covered&e) break;
            }
            if(!(covered&e)) return false;
        }
    }
    return true;
}
int AA[24],n;
bool path(int u,int rem){
    if(!rem) return true;
    for(int j=rem&~AA[u];j;j&=j-1){
        int v=lo(j); if(path(v,rem^(1<<v))) return true;
    }
    return false;
}
bool hasTarget(){
    // For the original graph and after any single addition, at least 36
    // complement edges remain. A witness has at most 10 off its four
    // unused vertices, so each unused vertex has degree at least 5.
    int H=0; for(int i=0;i<10;i++) if(pc(AA[i])>=5) H|=1<<i;
    for(int t:four[H]){
        int R=((1<<n)-1)^t, used=0;
        for(int u=R;u;u&=u-1){
            int i=lo(u);
            if(AA[i]&R) used|=1<<i;
            if(pc(used)>6) break;
        }
        if(pc(used)>6) continue;
        for(int pad=R^used;pc(used)<6;pad&=pad-1) used|=pad&-pad;
        for(int u=used;u;u&=u-1)
            if(path(lo(u),used^(u&-u))) return true;
    }
    return false;
}
int types[11],cnt[16],leftb[4];
void exactcheck(){
    n=10;
    for(int i=0;i<4;i++) cnt[1<<i]=leftb[i];
    for(int i=0;i<10;i++) AA[i]=A[i];
    for(int m=1;m<16;m++) for(int j=0;j<cnt[m];j++){
        AA[n]=m;
        for(int i=0;i<4;i++) if(m>>i&1) AA[i]|=1<<n;
        ++n;
    }
    if(n<14) return;
    ++profiles[slack];
    if(hasTarget()) return;
    ++freehosts[slack];
    for(int i=0;i<n;i++) for(int vs=AA[i]&~((2<<i)-1);vs;vs&=vs-1){
        int j=lo(vs); AA[i]^=1<<j; AA[j]^=1<<i;
        bool good=hasTarget(); AA[i]^=1<<j; AA[j]^=1<<i;
        if(!good) return;
    }
    ++hits[slack];
    printf("HIT s=%d complement:",n-10);
    for(int u=0;u<n;u++)for(int v=u+1;v<n;v++)if(AA[u]>>v&1)printf(" %d-%d",u,v);
    puts(""); fflush(stdout);
}
void groups(int j){
    if(j==11){exactcheck();return;}
    int m=types[j],lim=3;
    for(int z=0;z<4;z++) if(m>>z&1) lim=min(lim,leftb[z]);
    for(int h=0;h<=lim;h++){
        cnt[m]=h;groups(j+1);
        for(int z=0;z<4;z++)if(m>>z&1)--leftb[z];
    }
    for(int z=0;z<4;z++)if(m>>z&1)leftb[z]+=lim+1;
}
void rows(int z){
    if(z==4){
        int sum=b[0]+b[1]+b[2]+b[3]; if(sum<4) return;
        int u=4+anchor,v=u+1;
        if(min(d[u],d[v])<6 || max(d[u],d[v])!=7) return;
        ++templates[slack];
        if(!projection()) return;
        ++passed[slack];copy(b,b+4,leftb); groups(0); return;
    }
    for(int m:choices[z]){
        if(prevrow[z]>=0 && m<row[prevrow[z]]) continue;
        bool bad=false;
        for(int j=m;j;j&=j-1) if(d[4+lo(j)]==7){bad=true;break;}
        if(bad) continue;
        row[z]=m; b[z]=d[z]-pc(zpat[z])-pc(m); A[z]=zpat[z]|(m<<4);
        for(int j=m;j;j&=j-1){int v=4+lo(j); A[v]|=1<<z;++d[v];}
        rows(z+1);
        for(int j=m;j;j&=j-1){int v=4+lo(j); A[v]^=1<<z;--d[v];}
    }
}
int main(){
    int ei=0,ti=0;
    for(int u=0;u<10;u++) for(int v=u+1;v<10;v++) edgebit[u][v]=edgebit[v][u]=M(1)<<ei++;
    for(int m=1;m<16;m++) if(pc(m)>=2) types[ti++]=m;
    for(int m=0;m<1024;m++)for(int t=m;t;t=(t-1)&m)if(pc(t)==4)four[m].push_back(t);
    int pi=0,ci=0;
    for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){pr[pi][0]=i;pr[pi++][1]=j;}
    for(int i=4;i<10;i++)for(int j=i+2;j<10;j++){chord[ci][0]=i;chord[ci++][1]=j;}
    for(slack=0;slack<=2;slack++){
      for(int zz=0;zz<64;zz++) if(pc(zz)<=slack){
        fill(zpat,zpat+4,0);
        for(int i=0;i<6;i++)if(zz>>i&1){int u=pr[i][0],v=pr[i][1];zpat[u]|=1<<v;zpat[v]|=1<<u;}
        for(int ds=0;ds<81;ds++){
          int x=ds,cost=pc(zz);for(int i=0;i<4;i++){defi[i]=x%3;x/=3;cost+=defi[i];}
          if(cost>slack)continue;
          // Canonical labeled (F[Z],deficits) under S4. Order the rows
          // only under transpositions that preserve both.
          array<int,4> p={0,1,2,3}; bool keep=true;
          do{
            int g=0,h=0;
            for(int i=0;i<6;i++)if(zpat[p[pr[i][0]]]>>p[pr[i][1]]&1)g|=1<<i;
            for(int i=3;i>=0;i--)h=3*h+defi[p[i]];
            if(81*g+h<81*zz+ds){keep=false;break;}
          }while(next_permutation(p.begin(),p.end()));
          if(!keep)continue;
          for(int i=0;i<4;i++){
            d[i]=7-defi[i];choices[i].clear();prevrow[i]=-1;
            for(int j=0;j<i;j++)if(defi[i]==defi[j] && !((zpat[i]^zpat[j])&~((1<<i)|(1<<j))))prevrow[i]=j;
            for(int m=0;m<64;m++){int q=d[i]-pc(zpat[i])-pc(m);if(q>=0&&q<=3) choices[i].push_back(m);}
          }
          for(anchor=0;anchor<3;anchor++) for(int extras=0;extras<1024;extras++)if(pc(extras)==slack-cost){
            fill(A,A+10,0);
            for(int i=0;i<10;i++)if(!(extras>>i&1))link(chord[i][0],chord[i][1]);
            link(4+anchor,5+anchor);
            for(int i=4;i<10;i++)d[i]=pc(A[i]);rows(0);
          }
        }
      }
      printf("|F|=%d templates=%lld projected=%lld center_profiles=%lld target_free=%lld saturated=%lld\n",
             39-slack,templates[slack],passed[slack],profiles[slack],freehosts[slack],hits[slack]);
      fflush(stdout);
    }
}
'''
compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if compiler is None:
    print("C++ compiler unavailable")
else:
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp) / "anchor")
        subprocess.run([compiler, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                       input=src, text=True, check=True)
        try:
            subprocess.run([exe], check=True, timeout=278)
        except subprocess.TimeoutExpired:
            print("Time limit; only completed |F| rows above are certified.")
```
