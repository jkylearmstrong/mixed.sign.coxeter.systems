-- Quarto reads code annotations (`-- <1>`) only in languages whose comment marker it knows,
-- and it does not know Lean. Lean comments start with `--`, as in Haskell, so Lean blocks are
-- passed to Quarto as Haskell. Pandoc has no Lean highlighter, so nothing is lost.
function CodeBlock(el)
  if el.classes[1] == "lean" then
    el.classes[1] = "haskell"
    return el
  end
end
