# R41　单命中与普通初态

[研究结论](研究结论.md) 给出定理、适用范围、三组对照和固定前缀的增量。[证明](证明.md) 包含余数类推导、完整五段行表、最后失配和最小性。[验收](验收.md) 说明两轮复验、工具链、声明、公理、信任边界与本地命令。

|需要核对的内容|入口|
|---|---|
|指定 17 宽族和 $W=6h+5$ 扩展|[CollisionFamily.lean](Lean/CollisionFamily.lean)|
|普通零堆怎样决定两处红相位|[RippleMark.lean](Lean/RippleMark.lean)|
|各支的余步轨道与返回阶|[OrbitOrder.lean](Lean/OrbitOrder.lean)|
|同一组闭路计数与逐类容量|[PhaseTogether.lean](Lean/PhaseTogether.lean)|
|条件归约与半周期|[OriginMain.lean](Lean/OriginMain.lean)|
|周期 90 的循环负对照|[Counter90.lean](Control/Counter90.lean)|
|两轮的实际接收数据|[审计汇总](Evidence/audit.json) · [声明类型](Evidence/clean1/statements.txt) · [证明项路径](Evidence/paths.json)|

Lean 目录是主包新增成果。support 是固定父项源码、分发清单和重放程序。Baseline 提供旧候选筛、回执与原三表。Control 的独立循环检验和 Evidence 的证明引用读取器不进入主包的数学证明。各脚本都以本目录为相对文件基准。
