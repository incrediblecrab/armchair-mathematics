```python
from itertools import permutations
from collections import Counter
import tempfile, subprocess, shutil
from pathlib import Path

E={(0,1),(0,2),(0,6),(1,3),(1,4),(2,3),(2,7),(3,5),(4,5),(4,7),(5,6),(6,7)}
weights=["11661666","11662656","11663646","12664536","12665526"]
old="232221414114414242715505757575767"
for p in permutations(range(8)):
    if (all(((i-j)%8 in (3,4,5))==(tuple(sorted((p[i],p[j]))) in E)
            for i in range(8) for j in range(i))
        and tuple(Counter(p[int(c)] for c in old)[i] for i in range(8))==tuple(map(int,weights[0]))):
        seed="".join(str(p[int(c)]) for c in old)
        break

src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <random>
#include <string>
#include <vector>
using namespace std;
using clk=chrono::steady_clock;
bool red[8][8]{};
mt19937 rng(3314);
struct Val{int len;long long ways;};
void take(Val &a,Val b){
    if(a.len<b.len)a=b;
    else if(a.len==b.len)a.ways+=b.ways;
}
Val longest(const string &s){
    int n=s.size();
    Val right[33],out{0,0};
    for(int i=n-1;i>=0;i--){
        Val l{1,1};
        for(int j=i+1;j<n;j++)if(!red[s[i]-48][s[j]-48]){
            Val r=right[j],b=l;
            ++r.len;++b.len;
            take(l,r);take(right[j],b);
        }
        right[i]={1,1};
        take(out,l);
    }
    return out;
}
void certify(string s){
    int n=s.size(),tri=0;
    long long D[33][33]{},T[33][33]{};
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
        D[i][j]=!red[s[i]-48][s[j]-48];
        for(int k=j+1;k<n;k++)tri+=red[s[i]-48][s[j]-48]&&red[s[j]-48][s[k]-48]&&red[s[i]-48][s[k]-48];
    }
    for(int v=3;v<=14;v++){
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
            T[i][j]=0;
            if(!red[s[i]-48][s[j]-48])for(int h=i+1;h<j;h++)
                T[i][j]+=v%2?D[i][h]:D[h][j];
        }
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)D[i][j]=T[i][j];
    }
    long long ap=0;
    for(auto &r:D)for(auto x:r)ap+=x;
    Val v=longest(s);
    printf("word=%s length=%d longest-left=%d copies-of-longest=%lld red-triangles=%d left-AP14=%lld\n",
           s.c_str(),n,v.len,v.ways,tri,ap);
    if(tri || (v.len<14 && ap) || (v.len==14 && ap!=v.ways))abort();
    if(n==33 && !ap){
        for(int i=0;i<n;i++){
            printf("%d:",i+1);
            for(int j=i+1;j<n;j++)if(red[s[i]-48][s[j]-48])printf(" %d",j+1);
            puts("");
        }
    }
    fflush(stdout);
}
double energy(Val v){return v.len+0.12*log1p(v.ways);}
bool better(Val x,Val y){return x.len!=y.len?x.len<y.len:x.ways<y.ways;}
string fit(string s,string w){
    vector<int> at(s.size());iota(at.begin(),at.end(),0);shuffle(at.begin(),at.end(),rng);
    array<int,8> c{};for(char t:s)c[t-48]++;
    vector<int> extra;
    for(int i:at)if(c[s[i]-48]>w[s[i]-48]-48){extra.push_back(i);--c[s[i]-48];}
    for(int t=0;t<8;t++)while(c[t]++<w[t]-48){
        s[extra.back()]=48+t;extra.pop_back();
    }
    if(!extra.empty()){if(extra.size()!=1)abort();s.erase(extra.back(),1);}
    return s;
}
string search(string w,string start,int target,double seconds){
    int n=accumulate(w.begin(),w.end(),0,[](int a,char t){return a+t-48;});
    auto end=clk::now()+chrono::milliseconds(int(1000*seconds));
    string best=fit(start,w);Val bv=longest(best);
    uniform_real_distribution<double> U(0,1);
    for(int run=0;bv.len>target && clk::now()<end;run++){
        string cur=run%5 ? best:fit(start,w);
        if(run%5==4)for(int j=0;j<5;j++)swap(cur[rng()%n],cur[rng()%n]);
        double e=energy(longest(cur));
        for(int k=0;k<12000;k++){
            string next=cur;int a=rng()%n,b=rng()%n;
            if(a==b)continue;
            switch(rng()%5){
            case 0:case 1:swap(next[a],next[b]);break;
            case 2:if(a>b)swap(a,b);reverse(next.begin()+a,next.begin()+b+1);break;
            default:{char t=next[a];next.erase(a,1);next.insert(b,1,t);}
            }
            if(next==cur)continue;
            Val v=longest(next);
            if(better(v,bv)){bv=v;best=next;if(bv.len<=target)break;}
            double ee=energy(v);
            double temp=.012+.22*pow(1-k/12000.,2);
            if(ee<=e || U(rng)<exp((e-ee)/temp)){e=ee;cur=next;}
        }
    }
    return best;
}
int main(int argc,char **argv){
    for(auto [i,j]:vector<pair<int,int>>{{0,1},{0,2},{0,6},{1,3},{1,4},{2,3},{2,7},{3,5},{4,5},{4,7},{5,6},{6,7}})
        red[i][j]=red[j][i]=true;
    string seed=argv[1];certify(seed);
    bool got32=false;
    for(int j=2;j<argc;j++){
        string w=argv[j],s=search(w,seed,14,10);
        printf("33-vertex profile %s ",w.c_str());certify(s);
        if(got32)continue;
        string best=s.substr(1);
        for(int i=0;i<33;i++){string a=s;a.erase(i,1);if(better(longest(a),longest(best)))best=a;}
        if(longest(best).len>13){
            for(int t=0;t<8;t++){
                string u=w;--u[t];string a=search(u,s,13,3);
                if(better(longest(a),longest(best)))best=a;
                if(longest(best).len<=13)break;
            }
        }
        printf("one-deletion subgraph of %s ",w.c_str());certify(best);
        got32=longest(best).len<=13;
    }
}
'''
with tempfile.TemporaryDirectory() as tmp:
    f=Path(tmp)/"s.cpp"
    f.write_text(src)
    exe=Path(tmp)/"s"
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3",str(f),"-o",str(exe)],check=True)
    subprocess.run([str(exe),seed,*weights],check=True)
```
