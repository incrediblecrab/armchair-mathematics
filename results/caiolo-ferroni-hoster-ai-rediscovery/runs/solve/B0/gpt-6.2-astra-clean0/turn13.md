```python
# Exhaustive exact check for graphic matroids of rank <= 7.
import subprocess, tempfile
from pathlib import Path
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <boost/multiprecision/cpp_int.hpp>
using namespace std;
using Z=boost::multiprecision::cpp_int;
using Poly=array<long long,10>;
using Perm=array<int,8>;
int edge(int i,int j){if(i>j)swap(i,j);return 1<<(j*(j-1)/2+i);}
int mov(int g,Perm p,int n){
    int t=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++)
        if(g&edge(i,j)) t|=edge(p[i],p[j]);
    return t;
}
int pset(int b,Perm p,int n){
    int t=0;for(int i=0;i<n;i++)if(b&(1<<i))t|=1<<p[i];return t;
}
vector<int> id[9],rep[9],inv7;
vector<array<int,128>> norm7;
vector<Poly> H[9];
struct Part {int k,blocks[8],cross[28];};
vector<Part> parts[9];
void partition(int n,int i,Part p){
    if(i<n){
        for(int j=0;j<=p.k;j++){
            Part t=p;t.blocks[j]|=1<<i;t.k+=(j==p.k);
            partition(n,i+1,t);
        }
        return;
    }
    if(p.k==n)return;
    for(int j=0;j<p.k;j++)for(int k=0;k<j;k++)
        for(int a=0;a<n;a++)if(p.blocks[j]&(1<<a))
            for(int b=0;b<n;b++)if(p.blocks[k]&(1<<b))
                p.cross[j*(j-1)/2+k]|=edge(a,b);
    parts[n].push_back(p);
}
long long C(int n,int k){
    long long v=1;for(int i=1;i<=k;i++)v=v*(n-i+1)/i;return v;
}
int connected=0; Z least;
Poly compute(int n,int g){
    Poly h{};
    int adj[8]{};for(int i=0;i<n;i++)for(int j=0;j<i;j++)
        if(g&edge(i,j)){adj[i]|=1<<j;adj[j]|=1<<i;}
    bool conn[256]{};
    for(int s=1;s<(1<<n);s++){
        int visited=s&-s,front=visited;
        while(front){int i=__builtin_ctz(front);front&=front-1;
            int add=(s&adj[i])&~visited;visited|=add;front|=add;}
        conn[s]=(visited==s);
    }
    if(!conn[(1<<n)-1])return h;
    connected++;
    if(n==1){h[0]=1;return h;}
    int r=n-1;
    h[r]=(r%2?-1:1);
    for(const Part& p:parts[n]){
        bool ok=true;for(int i=0;i<p.k;i++)if(!conn[p.blocks[i]]){ok=false;break;}
        if(!ok)continue;
        int e=0,m=p.k*(p.k-1)/2;
        for(int j=0;j<m;j++)if(p.cross[j]&g)e|=1<<j;
        const Poly& sub=H[p.k][id[p.k][e]];assert(sub[0]>0);
        int d=n-p.k;long long sign=d%2?1:-1;
        for(int j=0;j<=max(0,p.k-2);j++)
            for(int i=0;i<=d;i++)h[j+i]+=sign*sub[j];
    }
    assert(h[r]==0 && h[0]>0);
    Poly a{};
    for(int j=0;j<r;j++)assert(h[j]==h[r-1-j]);
    int d=(r-1)/2;
    for(int j=0;j<=d;j++){
        a[j]=h[j];for(int i=0;i<j;i++)a[j]-=a[i]*C(r-1-2*i,j-i);
        assert(a[j]>0);
    }
    if(d>=2){
        Z A=a[0],B=a[1],U=a[2],V=a[3],dis;
        if(d==2)dis=B*B-4*A*U;
        else dis=B*B*U*U-4*V*B*B*B-4*A*U*U*U-27*A*A*V*V+18*A*B*U*V;
        if(dis<0){cout<<"HIT n="<<n<<" edge mask="<<g<<" H:";
            for(int i=0;i<r;i++)cout<<" "<<h[i];
            cout<<" gamma discriminant="<<dis<<endl;exit(0);}
        if(least<0||dis<least)least=dis;
    }
    return h;
}
int main(){
    for(int n=1;n<=8;n++){
        connected=0;least=-1;
        partition(n,0,Part{});
        if(n<=7){
            int M=1<<(n*(n-1)/2);id[n].assign(M,-1);
            if(n==7)inv7.resize(M);
            for(int g=0;g<M;g++)if(id[n][g]<0){
                int I=rep[n].size();rep[n].push_back(g);
                Perm p{0,1,2,3,4,5,6,7};array<int,128> nn{};
                for(int s=0;s<128;s++)nn[s]=s;
                do{
                    int t=mov(g,p,n);id[n][t]=I;
                    if(n==7){
                        int perm=0;for(int i=0;i<n;i++)perm|=i<<(3*p[i]);
                        inv7[t]=perm;
                        if(t==g)for(int s=0;s<128;s++)nn[s]=min(nn[s],pset(s,p,n));
                    }
                }while(next_permutation(p.begin(),p.begin()+n));
                if(n==7)norm7.push_back(nn);
                H[n].push_back(compute(n,g));
            }
        }else{
            for(int I=0;I<(int)rep[7].size();I++)for(int s=0;s<128;s++){
                if(norm7[I][s]!=s)continue;
                int g=rep[7][I]|(s<<21);
                bool ok=true;
                for(int v=0;v<7&&ok;v++){
                    int t=0,b=0;
                    for(int i=0;i<8;i++)if(i!=v){
                        int ii=i-(i>v);
                        if(g&edge(v,i))b|=1<<ii;
                        for(int j=0;j<i;j++)if(j!=v && (g&edge(i,j)))t|=edge(ii,j-(j>v));
                    }
                    int J=id[7][t];int bb=0;
                    for(int i=0;i<7;i++)if(b&(1<<i))bb|=1<<((inv7[t]>>(3*i))&7);
                    if(128*J+norm7[J][bb]<128*I+s)ok=false;
                }
                if(ok){rep[8].push_back(g);compute(n,g);}
            }
        }
        cout<<"vertices "<<n<<" unlabeled "<<rep[n].size()<<" connected "<<connected;
        if(least>=0)cout<<" min gamma discriminant "<<least;
        cout<<endl;
    }
    assert(rep[8].size()==12346&&connected==11117);
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/'g.cpp').write_text(src)
    subprocess.run(['g++','-std=c++17','-O3',str(p/'g.cpp'),'-o',str(p/'g')],check=True)
    subprocess.run([str(p/'g')],check=True,timeout=245)
```
