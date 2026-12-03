```python
import os, shutil, subprocess, tempfile, time
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="sieve8197-", dir=".")).resolve()
print("work:", work.name, flush=True)
src = r'''
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <memory>
#include <string>
#include <vector>
using namespace std;
using U=uint32_t; using V=uint64_t;
struct XY { int x,y; };
struct Entry { U key,id; };
const int n=8197;
V pw[34];
int mod1(int x,int p){return x<0?x+p:(x>=p?x-p:x);}
XY add(XY a,XY b,int p){return {mod1(a.x+b.x,p),mod1(a.y+b.y,p)};}
XY neg(XY a,int p){return {a.x?p-a.x:0,a.y?p-a.y:0};}
vector<XY> sums(const vector<XY>& c,int k,int w,int p,bool flip=false){
    vector<XY> v(pw[w]); v[0]={0,0};
    for(int j=0;j<w;j++){
        XY b=c[k+j]; if(flip)b=neg(b,p);
        XY m=neg(b,p); U z=pw[j];
        for(U i=0;i<z;i++){
            XY a=v[i]; v[i+z]=a;v[i+2*z]=add(a,b,p);v[i]=add(a,m,p);
        }
    }
    return v;
}
struct Dot { vector<vector<XY>> chunks; };
struct Cut{
    int a,r,g,p,h,m,o,shift=0;
    vector<XY> c,outer;
    vector<Entry> left;
    struct Right{int x,y;U id;};
    vector<Right> inner;
    vector<U> pos;
    vector<Dot> old;
    V nodes=0;
    Cut(int a_,int r_,double pop,int cap):a(a_),r(r_),g(r-a),p(n-r){
        c.resize(r+1);
        vector<int> inv(r+2);inv[1]=1;
        for(int i=2;i<=r;i++)inv[i]=p-(long long)(p/i)*inv[p%i]%p;
        int b=1;
        for(int k=0;k<=r;k++){
            c[k]={b,int((long long)b*k*(r-k)%p)};
            if(k<r)b=(long long)(p-b)*(r-k)%p*inv[k+1]%p;
        }
        h=min({g,cap,max(0,int(round((g+log(max(1.,pop))/log(3.))/2)))});
        m=min(12,g-h);o=g-h-m;
        auto L=sums(c,a+1,h,p);
        U space=p*p;
        while(((space-1)>>shift)+1>2*L.size())++shift;
        pos.assign(((space-1)>>shift)+2,0);
        for(XY z:L)++pos[((z.x*p+z.y)>>shift)+1];
        for(size_t i=1;i<pos.size();i++)pos[i]+=pos[i-1];
        auto next=pos;left.resize(L.size());
        for(U i=0;i<L.size();i++){
            U key=L[i].x*p+L[i].y;left[next[key>>shift]++]={key,i};
        }
        vector<XY>().swap(L);vector<U>().swap(next);
        auto R=sums(c,a+1+h,m,p,true);
        inner.resize(R.size());
        for(U i=0;i<R.size();i++)inner[i]={R[i].x,R[i].y,i};
        sort(inner.begin(),inner.end(),[](Right s,Right t){
            return s.x!=t.x?s.x<t.x:s.y<t.y;
        });
        outer=sums(c,a+1+h+m,o,p,true);
    }
};
vector<unique_ptr<Cut>> stage;
vector<V> pathcode;
vector<string> out;
vector<XY> base;
const string *root;
bool canonical(V code,int g){
    for(int j=0;j<g;j++,code/=3)if(code%3!=1)return code%3==2;
    return true;
}
void visit(int i,bool already){
    if(i==(int)stage.size()){
        string s=*root;
        for(int j=0;j<i;j++){
            V v=pathcode[j];
            for(int k=0;k<stage[j]->g;k++,v/=3)s.push_back(char('0'+v%3));
        }
        out.push_back(move(s));return;
    }
    Cut& t=*stage[i];int p=t.p,x=base[i].x,y=base[i].y;
    for(int j=0;j<i;j++){
        V v=pathcode[j];
        for(auto& tab:t.old[j].chunks){
            XY z=tab[v%729];v/=729;x+=z.x;y+=z.y;
        }
    }
    XY target{x%p,y%p};
    for(U q=0;q<t.outer.size();q++){
        XY s=add(target,t.outer[q],p);
        for(auto b:t.inner){
            U key=mod1(s.x+b.x,p)*p+mod1(s.y+b.y,p);
            U z=key>>t.shift;
            for(U k=t.pos[z];k<t.pos[z+1];k++){
                Entry e=t.left[k];if(e.key!=key)continue;
                V code=e.id+pw[t.h]*(b.id+pw[t.m]*q);
                if(!already&&!canonical(code,t.g))continue;
                ++t.nodes;pathcode[i]=code;
                visit(i+1,already||code!=(pw[t.g]-1)/2);
            }
        }
    }
}
int main(int argc,char** argv){
    int cap=argc>1?atoi(argv[1]):14,seconds=argc>2?atoi(argv[2]):165;
    auto start=chrono::steady_clock::now();
    pw[0]=1;for(int j=1;j<=33;j++)pw[j]=3*pw[j-1];
    vector<int> cuts;
    for(int r=6;r<=4098;r+=2){
        int p=n-r;bool ok=true;
        for(int i=2;i*i<=p;i++)if(p%i==0){ok=false;break;}
        if(ok)cuts.push_back(r);
    }
    vector<string> S={"1111111","2222222","2101210"};
    int a=6;
    ifstream ck("checkpoint");
    if(ck){
        size_t cnt;ck>>a>>cnt;S.resize(cnt);
        for(auto& s:S){ck>>s;if(!ck||s.size()!=size_t(a+1))return 2;}
    }
    int idx=upper_bound(cuts.begin(),cuts.end(),a)-cuts.begin();
    while(idx<(int)cuts.size()){
        int j=idx;double pop=S.size();stage.clear();
        do {
            int r=cuts[j],prev=j==idx?a:cuts[j-1];
            stage.emplace_back(new Cut(prev,r,pop,cap));
            auto& t=*stage.back();
            for(size_t u=0;u+1<stage.size();u++){
                Dot d;auto& pr=*stage[u];
                for(int k=pr.a+1;k<=pr.r;k+=6)
                    d.chunks.push_back(sums(t.c,k,min(6,pr.r-k+1),t.p,true));
                t.old.push_back(move(d));
            }
            pop=max(2.,pop*double(pw[r-prev])/(t.p*t.p));
            ++j;
        }while(j<(int)cuts.size()&&pop>40.);
        if(stage.front()->g>=24){
            cerr<<"joining from "<<a<<" to "<<stage.back()->r
                <<" roots "<<S.size()<<" left width "<<stage.front()->h<<endl;
        }
        pathcode.resize(stage.size());base.resize(stage.size());out.clear();
        for(auto& s:S){
            root=&s;
            for(size_t l=0;l<stage.size();l++){
                auto& t=*stage[l];int x=0,y=0;
                for(int k=0;k<=a;k++){
                    int d=s[k]-'1';x-=d*t.c[k].x;y-=d*t.c[k].y;
                }
                base[l]={mod1(x%t.p,t.p),mod1(y%t.p,t.p)};
            }
            visit(0,s.find_first_not_of('1')!=string::npos);
        }
        for(auto& t:stage){
            if(t->nodes!=2||t->g>=18||t->r<60||t->r>=4086)
                cout<<t->r<<":"<<t->nodes<<" ";
        }
        cout.flush();a=cuts[j-1];idx=j;S.swap(out);
        ofstream save("newpoint");save<<a<<" "<<S.size()<<"\n";
        for(auto& s:S)save<<s<<"\n";
        save.close();if(rename("newpoint","checkpoint"))return 3;
        if(S.empty())return 4;
        if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>seconds)break;
    }
    cout<<"\nfrontier "<<a<<" roots "<<S.size()<<endl;
}
'''
(work/"s.cpp").write_text(src)
cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
if cc:
    subprocess.run([cc,"-std=c++17","-O3","-DNDEBUG","s.cpp","-o","s"],cwd=work,check=True)
    try:
        subprocess.run(["./s","14","175"],cwd=work,timeout=265,check=True)
    except subprocess.TimeoutExpired:
        print("interrupted inside an unfinished stage")
    if (work/"checkpoint").exists():
        data=(work/"checkpoint").read_text().splitlines()
        a,count=map(int,data[0].split())
        print("\nsaved:",a,count)
        if count<=16:
            from collections import Counter
            for s in data[1:]:
                b=Counter(s).most_common(1)[0][0]
                print("baseline",int(b)-1,"exceptions",[(k,int(c)-1) for k,c in enumerate(s) if c!=b][:60])
        if a==4098:
            from math import comb
            n=8197
            w=[1]
            for k in range(4098):
                w.append(-w[-1]*(n-k)//(k+1))
            for s in data[1:]:
                z=sum((int(c)-1)*w[k] for k,c in enumerate(s))
                t=sum((int(c)-1)*w[k]*(n-2*k)**2 for k,c in enumerate(s))
                print("integer even rows: zero?",z==0,t==0,"residues mod 1000003",z%1000003,t%1000003)
else:
    print("no native compiler; use a NumPy join")
```
