```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <string>
#include <vector>
using namespace std;
using U=unsigned;
U bit(int i){return 1u<<i;}
int pc(U x){return __builtin_popcount(x);}
struct G{
    int n; U r[31]={},b[31]={};
    void edge(U *a,int i,int j){a[i]|=bit(j);a[j]|=bit(i);}
    bool close(int cap){
        U full=bit(n)-1;
        for(;;){
            U nr[31]={},nb[31]={};
            for(int i=0;i<n;++i){
                if((r[i]&b[i])||pc(b[i])>cap)return false;
                if(pc(b[i])==cap)nr[i]|=full&~(b[i]|bit(i));
            }
            int il[31][31]={},ir[31][31]={},ol[31][31]={},orr[31][31]={};
            for(int s=1;s<n;++s)for(int i=0,j=s;j<n;++i,++j){
                if(s>1){
                    il[i][j]=max(il[i+1][j],(r[i+1]&bit(j))?1+ir[i+1][j]:0);
                    ir[i][j]=max(ir[i][j-1],(r[i]&bit(j-1))?1+il[i][j-1]:0);
                }
            }
            for(int s=n-1;s>=1;--s)for(int i=0,j=s;j<n;++i,++j){
                if(j+1<n)ol[i][j]=max(ol[i][j+1],(r[i]&bit(j+1))?1+orr[i][j+1]:0);
                if(i)orr[i][j]=max(orr[i-1][j],(r[j]&bit(i-1))?1+ol[i-1][j]:0);
                if(max(il[i][j]+ol[i][j],ir[i][j]+orr[i][j])>=8){
                    if(r[i]&bit(j))return false;
                    edge(nb,i,j);
                }
                U in=(bit(j)-1)&~(bit(i+1)-1), out=full&~(in|bit(i)|bit(j));
                U cm=b[i]&b[j],f=0;
                if((cm&in)&&(cm&out))return false;
                if(cm&in)f|=out;
                if(cm&out)f|=in;
                nr[i]|=f&b[j]; nr[j]|=f&b[i];
            }
            bool changed=false;
            for(int i=0;i<n;++i){
                U x=nr[i]&~r[i];
                if(x||(nb[i]&~b[i]))changed=true;
                for(;x;x&=x-1)r[__builtin_ctz(x)]|=bit(i);
                r[i]|=nr[i]; b[i]|=nb[i];
            }
            if(!changed)return true;
        }
    }
};
G makeg(const string &w,int t,const vector<int>&types){
    int d=w.size();
    vector<int> core;
    for(int i=d-t;i<d;++i)core.push_back(i);
    core.push_back(d);
    for(int i=0;i<d-t;++i)core.push_back(i);
    vector<int> z;
    for(int g=0;g<=d+1;++g){
        for(int k=0;k<(int)types.size();++k)if(types[k]/2==g)z.push_back(d+1+k);
        if(g<=d)z.push_back(core[g]);
    }
    G q; q.n=z.size();
    int h=find(z.begin(),z.end(),d)-z.begin();
    for(int i=0;i<q.n;++i)for(int j=i+1;j<q.n;++j){
        int x=min(z[i],z[j]),y=max(z[i],z[j]);
        if(y==d)q.edge(q.b,i,j);
        else if(x==d)q.edge(q.r,i,j);
        else if(y<d){
            if(w[x]!='A'||w[y]!='B')q.edge(q.r,i,j);
        }else if(x<d){
            int p=z[i]==x?i:j, o=i+j-p;
            bool before=(p-h+q.n)%q.n < (o-h+q.n)%q.n;
            if(before!=(types[y-d-1]%2==0))q.edge(q.r,i,j);
        }
    }
    return q;
}
int main(){
    for(auto ab: {array<int,2>{8,9},{9,8},{9,9}}){
        int a=ab[0],b=ab[1],d=a+b,m=30-d;
        int nw=0,ncore=0,ncap=0,nrep=0;
        map<int,int> nh,hh; vector<int> ct(d+1),cc(d+1);
        for(U mask=0;mask<bit(d);++mask){
            if(pc(mask)!=a)continue;
            string w;int free=0,mat=0;
            for(int i=0;i<d;i++)if(mask&bit(i)){++free;w+='A';}
            else{w+='B';if(free){--free;++mat;}}
            if(mat!=min(a,b))continue;
            ++nw;
            int tm=d==17?10:d;
            for(int t=0;t<=tm;++t){
                if(!makeg(w,t,{}).close(d))continue;
                ++ncore;++cc[t];
                if(d==18){
                    string v=w; reverse(v.begin(),v.end());
                    for(char &x:v)x=(x=='A'?'B':'A');
                    if(make_pair(d-t,v)<make_pair(t,w))continue;
                }
                ++nrep;
                int total=0,before=0,after=0,nt=0;
                for(int g=0;g<=d+1;++g)for(int s=0;s<2;++s){
                    int lim=(d==17&&g<=t)?min(m,10-t):m;
                    int lo=0,hi=lim+1;
                    if(lim&&makeg(w,t,{2*g+s}).close(d)){
                        ++nt;lo=1;
                        while(hi-lo>1){
                            int mid=(hi+lo)/2;
                            if(makeg(w,t,vector<int>(mid,2*g+s)).close(d))lo=mid;
                            else hi=mid;
                        }
                    }
                    (g<=t?before:after)+=lo;
                }
                total=after+(d==17?min(before,10-t):before);
                ++nh[nt];++hh[min(m,total)];
                if(total>=m){++ncap;++ct[t];}
            }
        }
        printf("%d+%d matched=%d closed_cores=%d representatives=%d capacity_survivors=%d\n",a,b,nw,ncore,nrep,ncap);
        printf("closed by t:");for(int x:cc)printf(" %d",x);
        printf("\ncapacity survivors by t:");for(int x:ct)printf(" %d",x);
        printf("\nviable types:");for(auto [k,v]:nh)printf(" %d:%d",k,v);
        printf("\ncapacity (clamped at m):");for(auto [k,v]:hh)printf(" %d:%d",k,v);
        puts("");fflush(stdout);
    }
}
'''
with TemporaryDirectory() as td:
    p=Path(td)
    (p/"c.cc").write_text(cpp)
    subprocess.run(["c++","-std=c++17","-O3",str(p/"c.cc"),"-o",str(p/"c")],check=True)
    subprocess.run([str(p/"c")],check=True)
```
