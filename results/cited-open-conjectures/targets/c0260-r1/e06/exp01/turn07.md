```python
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import shutil, subprocess

# The remaining cases are subdivisions of edges of order-22 simple cubic
# graphs of girth 3 or 4. Count shortest-cycle-marked bases, retaining
# multiplicities. On a class-II base first try splitting each edge while
# keeping a single verified base coloring; if that fails, solve the
# constrained subdivision from scratch. Neither shortcut rejects a graph.
src = r'''
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
using namespace std;
using U=uint32_t; using M=uint64_t;
constexpr int N=22, V=24, E=36;
U A[V],endp[E],domain[E],at[V]; M d1[E],d2[E],boundary;
int q,label[V],ord[V],u[E],v[E],w[E],ec[E],use[6],m;
int block,first,lastDone,active,limit;
long long marked,class1,splitOK,directOK,visits;
bool stop,hit;
auto start=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
int pc(U t){return __builtin_popcount(t);}
int lo(U t){return __builtin_ctz(t);}
int lm(M t){return __builtin_ctzll(t);}
U b(int i){return U(1)<<i;}
M h(int i){return M(1)<<i;}
void toggle(int i,int j){A[i]^=b(j);A[j]^=b(i);}

bool better(int r,int end,int next){
    if(r==end)return false;
    int x=ord[r];if(pc(A[x])!=3)return false;
    int f[3],nf=0;U row=0;
    for(U t=A[x];t;t&=t-1){
        int y=lo(t);
        if(label[y]<0)f[nf++]=y;else row|=b(label[y]);
    }
    for(int k=0;k<nf;k++)row|=b(next+k);
    U diff=row^A[r];
    if(diff)return !!(row&(diff&-diff));
    if(r+1==end)return false;
    if(nf>2)abort();
    for(int k=0;k<nf;k++){label[f[k]]=next+k;ord[next+k]=f[k];}
    bool ok=better(r+1,end,next+nf);
    if(!ok && nf==2){
        int y=f[0],z=f[1];
        if(!(pc(A[y])==3 && pc(A[z])==3 && !((A[y]^A[z])&~(b(y)|b(z))))){
            swap(label[y],label[z]);swap(ord[next],ord[next+1]);
            ok=better(r+1,end,next+nf);
        }
    }
    for(int k=0;k<nf;k++)label[f[k]]=-1;
    return ok;
}
bool canonical(int end){
    for(int rot=0;rot<q;rot++)for(int dir:{1,-1}){
        for(int i=0;i<q;i++){int j=(rot+q+i*dir)%q;label[j]=i;ord[i]=j;}
        if(better(0,end,q))return false;
    }
    return true;
}
void edges(int nv){
    m=0;
    for(int x=0;x<nv;x++)for(U s=A[x]&~(b(x+1)-1);s;s&=s-1){
        int y=lo(s);u[m]=x;v[m]=y;endp[m++]=b(x)|b(y);
    }
}
bool three(M left){
    if(!left)return true;
    int j=-1,best=4;U ds=0;
    for(M t=left;t;t&=t-1){
        int i=lm(t);U d=7&~(at[u[i]]|at[v[i]]);int k=pc(d);
        if(k<best){best=k;j=i;ds=d;if(k<=1)break;}
    }
    for(;ds;ds&=ds-1){
        U c=ds&-ds;at[u[j]]|=c;at[v[j]]|=c;ec[j]=lo(c);
        bool ok=three(left^h(j));at[u[j]]^=c;at[v[j]]^=c;
        if(ok)return true;
    }
    return false;
}
bool pack(M left,int k){
    if(!left)return true;
    int i=-1,best=10000;
    for(M t=left;t;t&=t-1){
        int j=lm(t);
        int score=128*pc(domain[j])-12*!!(boundary&h(j))-__builtin_popcountll(d2[j]&left);
        if(score<best){best=score;i=j;}
    }
    for(U s=domain[i];s;s&=s-1){
        int c=lo(s),base=c<2?0:(c<2+k?2:2+k);
        if(!use[c]){
            bool ok=true;for(int z=base;z<c;z++)if(!use[z])ok=false;
            if(!ok)continue;
        }
        M restore=0;bool ok=true;
        for(M t=(c<2?d1[i]:d2[i])&left;t;t&=t-1){
            int j=lm(t);if(domain[j]&b(c)){
                domain[j]^=b(c);restore|=h(j);if(!domain[j]){ok=false;break;}
            }
        }
        w[i]=c;use[c]++;
        if(ok && pack(left^h(i),k))return true;
        use[c]--;for(;restore;restore&=restore-1)domain[lm(restore)]|=b(c);
    }
    return false;
}
bool coloring(int nv,int root){
    edges(nv);boundary=0;
    for(int i=0;i<m;i++){
        if(root>=0 && (endp[i]&A[root]))boundary|=h(i);
        d1[i]=d2[i]=0;U z=endp[i]|A[u[i]]|A[v[i]];
        for(int j=0;j<m;j++)if(i!=j){
            if(endp[j]&endp[i])d1[i]|=h(j);
            if(endp[j]&z)d2[i]|=h(j);
        }
    }
    fill(use,use+6,0);
    for(int i=0;i<m;i++)domain[i]=(boundary&h(i))?31:63;
    if(!pack(h(m)-1,root<0?4:3))return false;
    for(int c=0;c<6;c++){
        U z=0;int sz=0;
        for(int i=0;i<m;i++)if(w[i]==c){
            if((z&endp[i]) || (c==5 && (boundary&h(i))))abort();
            z|=endp[i];sz++;
        }
        if(c>=2){
            int t=0;for(int i=0;i<m;i++)t+=((endp[i]&z)==endp[i]);
            if(t!=sz)abort();
        }
    }
    return true;
}
void test(){
    marked++;edges(N);int k=0;M left=h(m)-1;
    for(int i=0;i<m;i++)if(u[i]==0){
        at[0]|=b(k);at[v[i]]|=b(k);ec[i]=k++;left^=h(i);
    }
    if(k!=3)abort();
    bool yes=three(left);fill(at,at+N,0);
    if(yes){
        for(int i=0;i<m;i++){
            U z=b(ec[i]);if((at[u[i]]|at[v[i]])&z)abort();
            at[u[i]]|=z;at[v[i]]|=z;
        }
        fill(at,at+N,0);class1++;return;
    }
    int a[E],d[E],old[E],sz=m;
    bool base=coloring(N,-1);
    copy(u,u+sz,a);copy(v,v+sz,d);copy(w,w+sz,old);
    for(int i=0;i<sz;i++){
        int x=a[i],y=d[i];
        toggle(x,y);toggle(x,N);toggle(y,N);
        bool ok=false;
        if(base){
            U cx=63,cy=63,visible=0;
            U nx=A[x]|A[N]|b(x)|b(N),ny=A[y]|A[N]|b(y)|b(N);
            for(int j=0;j<sz;j++)if(i!=j){
                U en=b(a[j])|b(d[j]),c=b(old[j]);
                if(en&A[N])visible|=c;
                if(en&(old[j]<2?b(x):nx))cx&=~c;
                if(en&(old[j]<2?b(y):ny))cy&=~c;
            }
            for(U s=cx;s && !ok;s&=s-1)for(U t=cy&~(s&-s);t;t&=t-1)
                if(((visible|(s&-s)|(t&-t))&60)!=60){ok=true;break;}
        }
        if(ok)splitOK++;
        else if(coloring(N+1,N))directOK++;
        else{
            printf("CANDIDATE root %d edges",N);
            for(int j=0;j<m;j++)printf(" %d-%d",u[j],v[j]);
            puts("");fflush(stdout);hit=stop=true;
        }
        toggle(y,N);toggle(x,N);toggle(x,y);
        if(stop)return;
    }
}
void search(int len);
void add(int len,int x,int nf,U old){
    int ins[3],k=0;
    for(U t=old;t;t&=t-1){
        int y=lo(t);
        if(q==4 && (A[x]&A[y])){while(k)toggle(x,ins[--k]);return;}
        toggle(x,y);ins[k++]=y;
    }
    for(int i=0;i<nf;i++){ins[k++]=len+i;toggle(x,len+i);}
    search(len+nf);while(k)toggle(x,ins[--k]);
}
void search(int len){
    if(stop)return;
    if((++visits&16383)==0 && sec()>limit){stop=true;return;}
    int x=0;while(x<len && pc(A[x])==3)x++;
    if(x==len && len<N)return;
    if(x>=2 && !canonical(x))return;
    bool enter=!active && (x>=9 || x==len);
    if(enter){block++;if(block<first)return;active=block;}
    if(x==len)test();
    else{
        int d=3-pc(A[x]);if(d<1 || d>2)abort();U free=0;
        for(int i=x+1;i<len;i++)if(pc(A[i])<3 && !(A[x]&b(i)))free|=b(i);
        if(len+d<=N)add(len,x,d,0);
        for(U t=free;t;t&=t-1){
            int i=lo(t);if(len+d-1<=N)add(len,x,d-1,b(i));
            if(d==2)for(U s=t&(t-1);s;s&=s-1)add(len,x,0,b(i)|b(lo(s)));
        }
    }
    if(enter){if(!stop)lastDone=block;active=0;}
}
int main(int argc,char**argv){
    q=atoi(argv[1]);first=atoi(argv[2]);limit=atoi(argv[3]);lastDone=first-1;
    fill(label,label+V,-1);
    for(int i=0;i<q;i++)toggle(i,(i+1)%q);
    search(q);
    if(!stop && splitOK+directOK!=33*(marked-class1))abort();
    printf("q=%d %s blocks started %d..%d last finished %d marked=%lld "
           "classI=%lld same-base split=%lld direct=%lld %.2fs\n",q,
           hit?"CANDIDATE":stop?"PARTIAL":"EXHAUSTIVE",first,block,lastDone,
           marked,class1,splitOK,directOK,sec());
}
'''
with TemporaryDirectory() as td:
    cpp, exe = Path(td)/"test.cc", Path(td)/"test"
    cpp.write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","-march=native",
                    str(cpp),"-o",str(exe)],check=True)
    t0 = monotonic()
    for q in (4,3):
        budget = int(277-(monotonic()-t0))
        if budget < 2:
            break
        r = subprocess.run([str(exe),str(q),"1",str(budget)],capture_output=True,
                           text=True,check=True,timeout=budget+8)
        print(r.stdout,end="",flush=True)
        if "CANDIDATE" in r.stdout:
            break
```
