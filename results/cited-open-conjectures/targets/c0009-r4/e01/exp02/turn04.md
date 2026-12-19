```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

# Insert whole runs. A forbidden path in a partial order survives every
# insertion. Branch on the unused label with the fewest legal insertion slots.
src = r'''
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;
using V=unsigned char __attribute__((vector_size(32)));
int k,m,a,n,w[24],priority_[24],solution[24];
long long reps,done,nodes,raw;
Clock::time_point deadline;
bool cutoff;
V loadv(const unsigned char *p){V x;memcpy(&x,p,32);return x;}
V mx(V x,V y){return x>y?x:y;}
bool red(int x,int y){int d=abs(x-y);return min(d,m-d)<k;}

// Each SIMD lane is one left endpoint of the current interval.
bool bad(const int *p,int t){
    alignas(32) unsigned char z[64],rbuf[64]={};
    memset(z,100,sizeof z);
    int s=0;
    for(int i=0;i<t;i++){memset(z+s,p[i],w[p[i]]);s+=w[p[i]];}
    if(s<a)return false;
    V first=loadv(z),one{}; one+=1;
    V l=one,r=one,zero{};
    for(int d=1;d<s;d++){
        V last=loadv(z+d);
        V diff=mx(first,last)-(first<last?first:last);
        V edge=((diff<k)|(diff>m-k))&(last<100);
        memcpy(rbuf,&r,32);
        V sub=loadv(rbuf+1),old=l;
        l=mx(old,(sub+one)&edge);
        r=mx(sub,(old+one)&edge);
        if(d+1>=a){
            V hit=(l>=a)|(r>=a);
            if(memcmp(&hit,&zero,32))return true;
        }
    }
    return false;
}
void insertat(const int *p,int t,int v,int j,int *q){
    memcpy(q,p,j*sizeof(int));q[j]=v;
    memcpy(q+j+1,p+j,(t-j)*sizeof(int));
}
bool dfs(const int *p,int t,unsigned used){
    if((++nodes&8191)==0 && Clock::now()>deadline)cutoff=true;
    if(cutoff)return false;
    if(t==m){memcpy(solution,p,m*sizeof(int));return true;}
    int best=-1,nb=100,q[24];
    unsigned slots=0;
    for(int ii=0;ii<m;ii++){
        int v=priority_[ii];
        if(used>>v&1)continue;
        int count=0;unsigned opts=0;
        for(int j=0;j<=t;j++){
            insertat(p,t,v,j,q);
            if(!bad(q,t+1)){
                opts|=1u<<j;
                if(++count>=nb)break;
            }
        }
        if(!count)return false;
        if(count<nb){best=v;nb=count;slots=opts;}
    }
    for(int j=0;j<=t;j++)if(slots>>j&1){
        insertat(p,t,best,j,q);
        if(dfs(q,t+1,used|(1u<<best)))return true;
        if(cutoff)break;
    }
    return false;
}
void certificate(){
    vector<int> z;
    printf("WITNESS (label,width) in host order:");
    for(int i=0;i<m;i++){
        int x=solution[i]; printf(" (%d,%d)",x,w[x]);
        z.insert(z.end(),w[x],x);
    }
    // Count images: peel the outermost vertex, keeping the other end fixed.
    // L_t(i,j) counts copies starting at i within [i,j], R_t(i,j) at j.
    long long L[33][33]={},R[33][33]={},T[33][33],U[33][33];
    for(int i=0;i<n;i++)for(int j=i;j<n;j++)L[i][j]=R[i][j]=1;
    for(int t=2;t<=a;t++){
        memset(T,0,sizeof T);memset(U,0,sizeof U);
        for(int d=1;d<n;d++)for(int i=0,j=d;j<n;i++,j++){
            bool e=red(z[i],z[j]);
            T[i][j]=T[i][j-1]+e*R[i+1][j];
            U[i][j]=U[i+1][j]+e*L[i][j-1];
        }
        memcpy(L,T,sizeof L);memcpy(R,U,sizeof R);
    }
    long long l=0,r=0,tr=0;
    for(int i=0;i<n;i++){
        l+=L[i][n-1];r+=R[0][i];
        for(int j=0;j<i;j++)for(int h=0;h<j;h++)
            tr+=!red(z[h],z[i])&&!red(z[h],z[j])&&!red(z[j],z[i]);
    }
    printf("\nred images identity/reflection %lld %lld; blue triangles %lld\n",l,r,tr);
    if(l||r||tr)abort();
}
bool widths(int i,int rem){
    if(i==m){
        if(rem)return false;
        for(int j=0;j<m;j++){
            int sum=0;for(int u=0;u<k;u++)sum+=w[(j+u)%m];
            if(sum>=a)return false;
        }
        raw++;
        for(int j=0;j<m;j++)for(int sign:{1,-1}){
            for(int u=0;u<m;u++){
                int v=w[(j+sign*u+m)%m];
                if(v>w[u])return false;
                if(v<w[u])break;
            }
        }
        reps++;
        for(int j=0;j<m;j++)priority_[j]=j;
        stable_sort(priority_,priority_+m,[](int x,int y){return w[x]>w[y];});
        int p[24]={priority_[0],priority_[1]};
        // Fix their relative order by host reversal, which exchanges L and R.
        if(dfs(p,2,(1u<<p[0])|(1u<<p[1])))return true;
        if(!cutoff)done++;
        return false;
    }
    int cap=min(a-k,rem-(m-i-1));
    for(int x=1;x<=cap;x++){
        w[i]=x;
        if(i>=k-1){
            int sum=0;for(int j=0;j<k;j++)sum+=w[i-j];
            if(sum>=a)break;
        }
        if(widths(i+1,rem-x))return true;
        if(cutoff)return false;
    }
    return false;
}
int main(){
    deadline=Clock::now()+chrono::seconds(248);
    int jobs[][2]={{4,9},{4,10},{3,11},{3,12},{4,11},{3,13},{3,14},
                   {5,9},{5,10}};
    for(auto &job:jobs){
        k=job[0];a=job[1];m=3*k-1;n=5*(a-1)/2;
        if(n>32)continue;
        raw=reps=done=nodes=0;cutoff=false;
        bool found=widths(0,n);
        printf("k=%d a=%d N=%d: %s; admissible labeled widths encountered %lld, "
               "dihedral reps encountered %lld, reps fully excluded %lld, DFS nodes %lld\n",
               k,a,n,found?"WITNESS":cutoff?"PARTIAL":"EXHAUSTED",
               raw,reps,done,nodes);fflush(stdout);
        if(found){certificate();break;}
        if(cutoff)break;
    }
}
'''
with TemporaryDirectory() as d:
    p, e = Path(d)/"runs.cpp", Path(d)/"runs"
    p.write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++") or "c++"
    subprocess.run([cc, "-O3", "-march=native", "-std=c++17", str(p), "-o", str(e)], check=True)
    subprocess.run([str(e)], check=True, timeout=262)
```
