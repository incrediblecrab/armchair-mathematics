```python
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using namespace std;
using Clock = chrono::steady_clock;
using V = unsigned char __attribute__((vector_size(32)));
using W = array<int, 20>;

int k, m, a, n, priority_[20], solution[20];
W w{};
V vk, vmk, va;
uint64_t nodes;
bool cutoff;
Clock::time_point deadline;

void setup(int K, int A) {
    k=K; m=3*k-1; a=A; n=5*(a-1)/2;
    vk=V{}+(unsigned char)k;
    vmk=V{}+(unsigned char)(m-k);
    va=V{}+(unsigned char)a;
}
V loadv(const unsigned char *p) { V x; memcpy(&x,p,32); return x; }
V mx(V x,V y) { return x>y ? x:y; }
bool red(int x,int y) { int d=abs(x-y); return min(d,m-d)<k; }

bool bad(const int *p,int t) {
    alignas(32) unsigned char z[64],shift[64]={};
    memset(z,100,sizeof z);
    int s=0;
    for(int i=0;i<t;i++) {
        memset(z+s,p[i],w[p[i]]);
        s+=w[p[i]];
    }
    if(s<a) return false;
    V first=loadv(z),one=V{}+1,zero{},l=one,r=one;
    for(int d=1;d<s;d++) {
        V last=loadv(z+d);
        V diff=mx(first,last)-(first<last?first:last);
        V edge=((diff<vk)|(diff>vmk))&(last<100);
        memcpy(shift,&r,32);
        V sub=loadv(shift+1),old=l;
        l=mx(old,(sub+one)&edge);
        r=mx(sub,(old+one)&edge);
        if(d+1>=a) {
            V hit=(l>=va)|(r>=va);
            if(memcmp(&hit,&zero,32)) return true;
        }
    }
    return false;
}

void insertat(const int *p,int t,int v,int j,int *q) {
    memcpy(q,p,j*sizeof(int)); q[j]=v;
    memcpy(q+j+1,p+j,(t-j)*sizeof(int));
}
bool dfs(const int *p,int t,unsigned used) {
    if((++nodes&1023)==0 && Clock::now()>=deadline) cutoff=true;
    if(cutoff) return false;
    if(t==m) { memcpy(solution,p,m*sizeof(int)); return true; }
    int best=-1,nb=100,q[20];
    unsigned slots=0;
    for(int ii=0;ii<m;ii++) {
        int v=priority_[ii];
        if(used>>v&1) continue;
        int count=0; unsigned opts=0;
        for(int j=0;j<=t;j++) {
            insertat(p,t,v,j,q);
            if(!bad(q,t+1)) {
                opts|=1u<<j;
                if(++count>=nb) break;
            }
        }
        if(!count) return false;
        if(count<nb) { best=v; nb=count; slots=opts; }
    }
    for(int j=0;j<=t;j++) if(slots>>j&1) {
        insertat(p,t,best,j,q);
        if(dfs(q,t+1,used|(1u<<best))) return true;
        if(cutoff) break;
    }
    return false;
}

// Independent certificate: select counts in runs, then inspect the two
// zigzags on the resulting sorted ranks. Weight by distinct host subsets.
long long images[2],choose_[33][33];
int selected[33];
void selections(const int *p,int t,int s,long long mult) {
    if(s==a) {
        for(int h=0;h<2;h++) {
            bool ok=true;
            int prev=h?a-1:0;
            for(int u=1;u<a;u++) {
                int next=(u%2) ? a-1-u/2 : u/2;
                if(h) next=a-1-next;
                if(!red(selected[prev],selected[next])) { ok=false; break; }
                prev=next;
            }
            if(ok) images[h]+=mult;
        }
        return;
    }
    if(t==m) return;
    int x=p[t];
    for(int count=0;count<=min(w[x],a-s);count++) {
        if(count) selected[s+count-1]=x;
        selections(p,t+1,s+count,mult*choose_[w[x]][count]);
    }
}
int certificate(const int *p) {
    images[0]=images[1]=0;
    selections(p,0,0,1);
    vector<int> z;
    for(int i=0;i<m;i++) z.insert(z.end(),w[p[i]],p[i]);
    int triangles=0;
    for(int i=0;i<(int)z.size();i++) for(int j=0;j<i;j++) for(int h=0;h<j;h++)
        triangles+=!(red(z[i],z[j])||red(z[j],z[h])||red(z[h],z[i]));
    return triangles;
}

struct Job {
    int K,A,seconds;
    vector<W> reps;
    size_t excluded=0;
    uint64_t raw=0;
    bool prepared=false;
};
void enumerate(Job& job,int i,int rem) {
    if(i==m) {
        if(rem) return;
        for(int j=m-k+1;j<m;j++) {
            int s=0;
            for(int t=0;t<k;t++) s+=w[(j+t)%m];
            if(s>=a) return;
        }
        job.raw++;
        for(int j=0;j<m;j++) for(int sign:{1,-1}) {
            for(int u=0;u<m;u++) {
                int v=w[(j+sign*u+m)%m];
                if(v>w[u]) return;
                if(v<w[u]) break;
            }
        }
        job.reps.push_back(w);
        return;
    }
    int cap=min(a-k,rem-(m-i-1));
    for(int x=1;x<=cap;x++) {
        w[i]=x;
        if(i>=k-1) {
            int sum=0;
            for(int j=0;j<k;j++) sum+=w[i-j];
            if(sum>=a) break;
        }
        enumerate(job,i+1,rem-x);
    }
}
bool run(Job& j,Clock::time_point until) {
    setup(j.K,j.A);
    if(!j.prepared) {
        w.fill(0); enumerate(j,0,n); j.prepared=true;
    }
    nodes=0; cutoff=false; deadline=until;
    while(j.excluded<j.reps.size() && Clock::now()<deadline) {
        w=j.reps[j.excluded];
        for(int i=0;i<m;i++) priority_[i]=i;
        stable_sort(priority_,priority_+m,[](int x,int y){return w[x]>w[y];});
        int p[20]={priority_[0],priority_[1]};
        // Host reversal exchanges the two forbidden orientations.
        if(dfs(p,2,(1u<<p[0])|(1u<<p[1]))) {
            int tri=certificate(solution);
            printf("WITNESS k=%d a=%d N=%d host (label,width):",k,a,n);
            for(int i=0;i<m;i++) printf(" (%d,%d)",solution[i],w[solution[i]]);
            printf("\nred images identity/reflection %lld %lld; blue triangles %d\n",
                   images[0],images[1],tri);
            if(images[0]||images[1]||tri) abort();
            return true;
        }
        if(cutoff) break;
        j.excluded++;
    }
    printf("k=%d a=%d N=%d: %s; clique-admissible labeled widths %llu; "
           "whole dihedral width orbits excluded %zu/%zu; nodes this slice %llu\n",
           k,a,n,j.excluded==j.reps.size()?"EXHAUSTED":"PARTIAL",
           (unsigned long long)j.raw,j.excluded,j.reps.size(),(unsigned long long)nodes);
    fflush(stdout);
    return false;
}

int main() {
    for(int i=0;i<=32;i++) {
        choose_[i][0]=choose_[i][i]=1;
        for(int j=1;j<i;j++) choose_[i][j]=choose_[i-1][j-1]+choose_[i-1][j];
    }
    setup(3,10);
    int p[]={3,1,5,2,7,4,0,6}, widths[]={1,3,1,4,5,4,1,3};
    for(int i=0;i<8;i++) w[p[i]]=widths[i];
    if(!bad(p,8)||certificate(p)!=0||images[0]!=26||images[1]!=26) abort();
    setup(3,11);
    if(bad(p,8)||certificate(p)!=0||images[0]||images[1]) abort();

    vector<Job> jobs={{4,9,55},{4,10,80},{3,11,10},{3,12,10},
                      {3,13,10},{3,14,10},{5,9,18},{5,10,12},{4,11,15}};
    auto end=Clock::now()+chrono::seconds(250);
    for(auto& j:jobs) {
        if(Clock::now()>=end) break;
        if(run(j,min(end,Clock::now()+chrono::seconds(j.seconds)))) return 0;
    }
    for(auto& j:jobs) {
        if(Clock::now()>=end) break;
        if((!j.prepared||j.excluded<j.reps.size()) && run(j,end)) return 0;
    }
}
'''
with TemporaryDirectory() as d:
    p, e = Path(d)/"runs.cpp", Path(d)/"runs"
    p.write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++") or "c++"
    subprocess.run([cc, "-O3", "-march=native", "-std=c++17", str(p), "-o", str(e)], check=True)
    subprocess.run([str(e)], check=True, timeout=270)
```
