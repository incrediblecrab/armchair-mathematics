```python
from pathlib import Path
import tempfile, subprocess, shutil

# For p=23 with nonadjacent neighbors of x, suppress x to obtain a simple
# cubic H of order 22. One proper 3-edge-coloring certifies ALL subdivisions:
# call the subdivided edge uv ordinary A, and the third matching M induced.
# On M the conflict graph in H-uv is connected (uv lies on an alternating
# ordinary cycle), has max degree 4, and has a vertex of degree <=3 at u.
# Greedy coloring toward that vertex uses four colors. Color ux ordinary A.
# The additional induced edge xv sees at most three M-edges (at u, v and
# the other ordinary neighbor of v). Only two M-edges and xv meet N(x).
# Thus b<=3. For non-3-edge-colorable H, solve EACH subdivision explicitly.
#
# Generate cubic H anchored at a shortest cycle, quotienting by the dihedral
# symmetries of that cycle. Multiple inequivalent shortest cycles are allowed:
# the counted objects are cycle-marked graphs, not unmarked graphs.
src = r'''
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
using namespace std;
using U=uint32_t; using M=uint64_t;
constexpr int V=25,E=38;
U a[V],en[E],dm[E]; M near1[E],near2[E],boundary;
int n,q,mode,lab[V],ordr[V],eu[E],ev[E],color[E],uses[6],m;
int lim,fromBlock,block,active,doneBlock;
long long marked,cls1,explicitTests,visits;
bool stopflag,hit;
auto start=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
int pc(U t){return __builtin_popcount(t);}
int lo(U t){return __builtin_ctz(t);}
int lm(M t){return __builtin_ctzll(t);}
U b(int i){return U(1)<<i;}
M ebit(int i){return M(1)<<i;}
int deg(int i){return 3-(mode && i==0);}
void toggle(int i,int j){a[i]^=b(j);a[j]^=b(i);}

bool better(int r,int end,int next){
    if(r==end)return false;
    int u=ordr[r];
    if(pc(a[u])!=deg(u))return false;
    U row=0;int f[3],nf=0;
    for(U t=a[u];t;t&=t-1){
        int v=lo(t);if(lab[v]<0)f[nf++]=v;else row|=b(lab[v]);
    }
    for(int k=0;k<nf;k++)row|=b(next+k);
    U diff=row^a[r];
    if(diff)return !!(row&(diff&-diff));
    if(r+1==end)return false;
    if(nf>2)abort();
    for(int k=0;k<nf;k++){lab[f[k]]=next+k;ordr[next+k]=f[k];}
    bool found=better(r+1,end,next+nf);
    if(!found && nf==2){
        int v=f[0],w=f[1];
        if(!(pc(a[v])==deg(v) && pc(a[w])==deg(w) &&
             !((a[v]^a[w])&~(b(v)|b(w))))){
            swap(lab[v],lab[w]);swap(ordr[next],ordr[next+1]);
            found=better(r+1,end,next+nf);
        }
    }
    for(int k=0;k<nf;k++)lab[f[k]]=-1;
    return found;
}
bool canonical(int end){
    for(int rot=0;rot<(mode?1:q);rot++)for(int dir:{1,-1}){
        for(int i=0;i<q;i++){
            int u=(rot+q+i*dir)%q;
            lab[u]=i;ordr[i]=u;
        }
        if(better(0,end,q))return false;
    }
    return true;
}
bool allowed(int u,int v){
    if(q==3)return true;
    if(a[u]&a[v])return false;
    U reached=a[u]|b(u);
    for(int d=2;d<=q-3;d++){
        U z=reached;
        for(U t=reached;t;t&=t-1)z|=a[lo(t)];
        reached=z;
        if(reached&a[v])return false;
    }
    return true;
}
void edges(int nv){
    m=0;
    for(int u=0;u<nv;u++)for(U s=a[u]&~(b(u+1)-1);s;s&=s-1){
        int v=lo(s);eu[m]=u;ev[m]=v;en[m++]=b(u)|b(v);
    }
}
U at[V]; int ec[E];
bool three(M left){
    if(!left)return true;
    int j=-1,best=4;U ds=0;
    for(M t=left;t;t&=t-1){
        int i=lm(t);U d=7&~(at[eu[i]]|at[ev[i]]);
        int k=pc(d);
        if(k<best){best=k;j=i;ds=d;if(k<=1)break;}
    }
    for(;ds;ds&=ds-1){
        U col=ds&-ds;at[eu[j]]|=col;at[ev[j]]|=col;ec[j]=lo(col);
        bool ok=three(left^ebit(j));
        at[eu[j]]^=col;at[ev[j]]^=col;
        if(ok)return true;
    }
    return false;
}
bool pack(M left,int k){
    if(!left)return true;
    int i=-1,score=10000;
    for(M t=left;t;t&=t-1){
        int j=lm(t);
        int s=128*pc(dm[j])-12*!!(boundary&ebit(j))-__builtin_popcountll(near2[j]&left);
        if(s<score){score=s;i=j;}
    }
    for(U ds=dm[i];ds;ds&=ds-1){
        int c=lo(ds);
        int base=c<2?0:(c<2+k?2:2+k);
        if(c>base && !uses[c]){
            bool ok=true;for(int d=base;d<c;d++)if(!uses[d])ok=false;
            if(!ok)continue;
        }
        U z=b(c);M restore=0;bool ok=true;
        for(M t=(c<2?near1[i]:near2[i])&left;t;t&=t-1){
            int j=lm(t);
            if(dm[j]&z){
                dm[j]^=z;restore|=ebit(j);if(!dm[j]){ok=false;break;}
            }
        }
        color[i]=c;uses[c]++;
        if(ok && pack(left^ebit(i),k))return true;
        uses[c]--;
        for(;restore;restore&=restore-1)dm[lm(restore)]|=z;
    }
    return false;
}
void lobe(int nv,int x){
    edges(nv);boundary=0;
    for(int i=0;i<m;i++){
        if(en[i]&a[x])boundary|=ebit(i);
        near1[i]=near2[i]=0;U z=en[i]|a[eu[i]]|a[ev[i]];
        for(int j=0;j<m;j++)if(i!=j){
            if(en[j]&en[i])near1[i]|=ebit(j);
            if(en[j]&z)near2[i]|=ebit(j);
        }
    }
    fill(uses,uses+6,0);
    for(int i=0;i<m;i++)dm[i]=(boundary&ebit(i))?31:63;
    explicitTests++;
    if(!pack(ebit(m)-1,3)){
        printf("CANDIDATE p=%d root=%d lex edges:",nv,x);
        for(int i=0;i<m;i++)printf(" %d-%d",eu[i],ev[i]);
        puts("");fflush(stdout);hit=stopflag=true;return;
    }
    for(int c=0;c<6;c++){
        int sz=0;U vs=0;
        for(int i=0;i<m;i++)if(color[i]==c){
            if((vs&en[i]) || (c==5 && (boundary&ebit(i))))abort();
            vs|=en[i];sz++;
        }
        if(c>=2){
            int cnt=0;for(int i=0;i<m;i++)cnt+=((vs&en[i])==en[i]);
            if(cnt!=sz)abort();
        }
    }
}
void test(){
    marked++;
    if(mode){lobe(n,0);return;}
    edges(n);
    M left=ebit(m)-1;int k=0;
    for(int i=0;i<m;i++)if(eu[i]==0){
        at[0]|=b(k);at[ev[i]]|=b(k);ec[i]=k++;
        left^=ebit(i);
    }
    if(k!=3)abort();
    bool yes=three(left);fill(at,at+n,0);
    if(yes){
        cls1++;
        for(int i=0;i<m;i++){
            U z=b(ec[i]);
            if((at[eu[i]]|at[ev[i]])&z)abort();
            at[eu[i]]|=z;at[ev[i]]|=z;
        }
        fill(at,at+n,0);return;
    }
    for(int u=0;u<n;u++)for(U t=a[u]&~(b(u+1)-1);t;t&=t-1){
        int v=lo(t);toggle(u,v);toggle(u,n);toggle(v,n);
        lobe(n+1,n);
        toggle(v,n);toggle(u,n);toggle(u,v);
        if(stopflag)return;
    }
}
void search(int len);
void add(int len,int v,int nf,U old){
    int ins[3],k=0;
    for(U t=old;t;t&=t-1){
        int w=lo(t);
        if(!allowed(v,w)){
            while(k>0)toggle(v,ins[--k]);
            return;
        }
        toggle(v,w);ins[k++]=w;
    }
    for(int i=0;i<nf;i++){ins[k++]=len+i;toggle(v,len+i);}
    search(len+nf);
    while(k>0)toggle(v,ins[--k]);
}
void search(int len){
    if(stopflag)return;
    if((++visits&32767)==0 && sec()>lim){stopflag=true;return;}
    int v=0;while(v<len && pc(a[v])==deg(v))v++;
    if(v==len && len<n)return;
    if(v>=2 && !canonical(v))return;
    bool entry=!active && (v>=9 || v==len);
    if(entry){
        block++;
        if(block<fromBlock)return;
        active=block;
    }
    if(v==len)test();
    else{
        int d=deg(v)-pc(a[v]);if(d<1 || d>2)abort();
        U avail=0;
        for(int i=v+1;i<len;i++)if(pc(a[i])<deg(i) && !(a[v]&b(i)))avail|=b(i);
        if(len+d<=n)add(len,v,d,0);
        for(U t=avail;t;t&=t-1){
            int i=lo(t);if(len+d-1<=n)add(len,v,d-1,b(i));
            if(d==2)for(U s=t&(t-1);s;s&=s-1)add(len,v,0,b(i)|b(lo(s)));
        }
    }
    if(entry){if(!stopflag)doneBlock=block;active=0;}
}
int main(int argc,char**argv){
    if(argc!=6)return 2;
    n=atoi(argv[1]);q=atoi(argv[2]);mode=atoi(argv[3]);
    fromBlock=atoi(argv[4]);lim=atoi(argv[5]);doneBlock=fromBlock-1;
    fill(lab,lab+V,-1);
    for(int i=0;i<q;i++)toggle(i,(i+1)%q);
    search(q);
    printf("n=%d girth=%d %s %s blocks started %d..%d last finished %d; "
           "marked=%lld class1=%lld explicit b<=3 tests=%lld %.2fs\n",n,q,
           mode?"root-triangle":"cubic-base",hit?"CANDIDATE":stopflag?"PARTIAL":"EXHAUSTIVE",
           fromBlock,block,doneBlock,marked,cls1,explicitTests,sec());
}
'''
td = Path(tempfile.mkdtemp(prefix="lobe23-"))
cpp, exe = td/"lobe.cc", td/"lobe"
cpp.write_text(src)
subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17","-march=native",
                str(cpp),"-o",str(exe)],check=True)
print("Local executable for later shards:",exe,flush=True)
for args in [(14,3,1,1,2), (17,3,1,1,8), (18,5,0,1,10),
             (22,7,0,1,10), (22,6,0,1,25), (22,5,0,1,215)]:
    subprocess.run([str(exe),*map(str,args)],check=True)
```
