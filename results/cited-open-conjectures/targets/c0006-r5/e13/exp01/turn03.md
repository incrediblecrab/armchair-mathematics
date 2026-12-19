```python
from pathlib import Path
import subprocess, shutil, time

work = Path("mc7_four_jmgwd_ov").resolve()
assert (work/"screen.cpp").is_file()
cpp = (work/"screen.cpp").read_text().split("bool screen(int g,U d)")[0]
cpp += r'''
#include <cstdio>
#include <map>
#include <cassert>
#include <tuple>

Sat clauses(int g,U d){
    Sat s;
    for(const auto &q:groups[g]){
        if(d&(bit(q.a)|bit(q.b)))continue;
        for(U support:q.supports)if(!(support&d)){
            s.imp[q.c][q.a]|=bit(q.b);s.imp[q.c][q.b]|=bit(q.a);
            if(q.a==q.b)s.unit[1-q.c]|=bit(q.a);
            break;
        }
    }
    return s;
}
U alive,best;
int score;
void minblue(const Sat &s,U b,U r){
    if(pop(b)>=score)return;
    U left=alive&~(b|r), scan=left, match=left;
    int pivot=-1,deg=0,lb=pop(b);
    while(scan){
        int i=idx(scan);scan&=scan-1;
        U nb=s.imp[1][i]&left;
        int n=pop(nb);
        if(n>deg){deg=n;pivot=i;}
        if((match&bit(i))&&(match&nb)){
            U w=match&nb;
            match&=~(bit(i)|(w&-w));
            if(++lb>=score)return;
        }
    }
    if(!deg){best=b;score=pop(b);return;}
    U B=b,R=r;
    if(s.prop(B,R,bit(pivot),0))minblue(s,B,R);
    if(s.prop(b,r,0,bit(pivot)))minblue(s,b,r);
}
int modelcount(const Sat &s,U b,U r,int lim){
    if(!lim)return 0;
    U free=alive&~(b|r);
    if(!free)return 1;
    U constrained=0;
    for(U z=free;z;z&=z-1){
        int i=idx(z);
        if((s.imp[0][i]|s.imp[1][i])&free)constrained|=bit(i);
    }
    if(!constrained)return int(min<U>(lim,bit(pop(free))));
    U v=constrained&-constrained,B=b,R=r;
    int m=0;
    if(s.prop(B,R,0,v))m=modelcount(s,B,R,lim);
    if(m<lim&&s.prop(b,r,v,0))m+=modelcount(s,b,r,lim-m);
    return m;
}
void put(FILE *f,U x){assert(fwrite(&x,8,1,f)==1);}
int main(int argc,char**argv){
    ifstream in(argv[1]),gaps(argv[2]);FILE *out=fopen(argv[3],"wb");
    assert(in&&gaps&&out);
    for(int i=0;i<39;i++){string s;in>>s;for(int j=0;j<39;j++)mat[i][j]=s[j]-'0';}
    int nc;in>>nc;prepare();
    map<int,int> hfree,hmodels;
    long long nrow=0,profiles=0,pass=0;
    for(int z=0;z<nc;z++){
        U d,F,d0;in>>d0;gaps>>d>>F;assert(d==d0);
        alive=(bit(39)-1)^d;
        int coreblue=0;
        for(int i=0;i<39;i++)if(alive&bit(i))
            for(int j=0;j<i;j++)if((alive&bit(j))&&!mat[i][j])coreblue++;
        put(out,d);put(out,F);
        vector<int> minima;
        for(U gg=F;gg;gg&=gg-1){
            int g=idx(gg);
            Sat s=clauses(g,d);
            U b=0,r=0;
            assert(s.prop(b,r,s.unit[0],s.unit[1]));
            for(U x=alive&~(b|r);x;x&=x-1){
                U v=x&-x,B=b,R=r;
                if((b|r)&v)continue;
                if(!s.prop(B,R,0,v)){assert(s.prop(b,r,v,0));continue;}
                B=b;R=r;
                if(!s.prop(B,R,v,0))assert(s.prop(b,r,0,v));
            }
            U free=alive&~(b|r);
            score=40;minblue(s,b,r);
            assert(score<=35 && (best&b)==b && !(best&r));
            for(U x=alive;x;x&=x-1){
                int i=idx(x);
                assert((best&bit(i)) ? !(s.imp[0][i]&best) : !(s.imp[1][i]&(alive^best)));
            }
            minima.push_back(score);
            // d,F are followed by one record per set gap bit: forced blue,
            // forced red, a minimum-blue model, then blue/red incompatibility
            // masks with larger free neighbours for each free vertex in order.
            put(out,b);put(out,r);put(out,best);
            for(U x=free;x;x&=x-1){
                int i=idx(x);U higher=x&(x-1);
                put(out,s.imp[0][i]&higher);put(out,s.imp[1][i]&higher);
            }
            hfree[pop(free)]++;nrow++;
            if(z%127==0)hmodels[modelcount(s,b,r,1024)]++;
        }
        for(int i=0;i<(int)minima.size();i++)for(int j=i;j<(int)minima.size();j++)
        for(int k=j;k<(int)minima.size();k++)for(int l=k;l<(int)minima.size();l++){
            profiles++;
            pass+=coreblue+minima[i]+minima[j]+minima[k]+minima[l]<=180;
        }
    }
    assert(fclose(out)==0);
    cout<<argv[1]<<" domains "<<nrow<<" profiles "<<profiles<<" edge-bound survivors "<<pass
        <<" free-variable histogram";
    for(auto x:hfree)cout<<" "<<x.first<<":"<<x.second;
    cout<<"\nsampled domain-size histogram (capped at 1024)";
    for(auto x:hmodels)cout<<" "<<x.first<<":"<<x.second;
    cout<<endl;
}
'''
(work/"domains.cpp").write_text(cpp)
cc = shutil.which("g++") or shutil.which("clang++")
subprocess.run([cc,"-std=c++17","-O3","domains.cpp","-o","domains"],cwd=work,check=True)
t0=time.monotonic()
for stem in (work/"keys").read_text().split():
    if (work/(stem+".dom")).exists():
        continue
    left=260-(time.monotonic()-t0)
    if left<=0:
        break
    try:
        p=subprocess.run(["./domains",stem+".in",stem+".gaps",stem+".tmpdom"],
                         cwd=work,timeout=left,check=True,capture_output=True,text=True)
    except subprocess.TimeoutExpired:
        print("slice ended at",stem,flush=True)
        break
    (work/(stem+".tmpdom")).replace(work/(stem+".dom"))
    print(p.stdout.strip(),flush=True)
print("completed domain files:",len(list(work.glob("*.dom"))),flush=True)
```
