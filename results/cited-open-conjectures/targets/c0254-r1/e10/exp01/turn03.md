```python
from pathlib import Path
import subprocess, time

w, = Path.cwd().glob("arm21-*/gen.cpp")
w = w.parent
s = (w/"gen.cpp").read_text()
i = s.index("template<class Emit> void kernels")
s = s[:i] + r'''
bool reducible(const G& g,int u,int v){
    U a=g.a[u]^bit(v), b=g.a[v]^bit(u);
    return a!=b && !(g.a[first(a)] & (a&(a-1))) && !(g.a[first(b)] & (b&(b-1)));
}
uint64_t priority(const G& g,int u,int v){
    U layer=bit(u)|bit(v),used=layer;
    uint64_t z=0;
    for(int k=0;k<8;k++){
        U q=0;
        for(U t=layer;t;t&=t-1)q|=g.a[first(t)];
        layer=q&~used;
        if(!layer)return z<<(5*(8-k));
        used|=layer; z=(z<<5)+pop(layer);
    }
    return z;
}
bool keep_insert(const G& g,int p,int q){
    uint64_t z=priority(g,p,q);
    for(int u=0;u<g.n;u++)
        for(U t=g.a[u]&~(bit(u+1)-1);t;t&=t-1){
            int v=first(t);
            if(reducible(g,u,v) && priority(g,u,v)>z)return false;
        }
    return true;
}
''' + s[i:]
old = "g.add(x,p);g.add(y,p);g.add(v,q);g.add(w,q);g.add(p,q);emit(g);"
assert s.count(old)==1
s = s.replace(old, old.replace("emit(g);","if(keep_insert(g,p,q))emit(g);"))
s = s[:s.index("#ifndef DRIVER")] + r'''
int main(int argc,char** argv){
    int n=stoi(argv[1]),shard=stoi(argv[2]),mod=stoi(argv[3]);
    set<string> names; long long emitted=0;
    kernels(n,[&](const G& g){++emitted;names.insert(canon(g));},shard,mod);
    string file="K"+to_string(n);
    if(mod!=1)file+="."+to_string(shard)+"of"+to_string(mod);
    ofstream f(file);for(const auto& s:names)f<<s<<"\n";
    f.close();assert(f);
    cout<<file<<" retained constructions "<<emitted<<" distinct "<<names.size()<<endl;
}
'''
(w/"fast.cpp").write_text(s)
subprocess.run(["g++","-std=c++17","-O3","-mpopcnt","fast.cpp","-o","fast"],cwd=w,check=True)
for command, known in [(["./fast","18","0","1"],41301),
                       (["./fast","20","0","8"],None)]:
    start=time.monotonic()
    out=subprocess.check_output(command,cwd=w,text=True).strip()
    print(out,"seconds",round(time.monotonic()-start,2),flush=True)
    if known is not None: assert int(out.split()[-1])==known
```
